(* SBC7_19135.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19135) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_19135_00 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LE0RD_1RA0LC_1LD1LE_---1RG_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_1RE0LD_1LA0RC_1RD1RE_---1LG_0RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_19135_01 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LE0RD_1RA0LC_1LD1LE_---1RG_1LG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_1RE0LD_1LA0RC_1RD1RE_---1LG_1RG0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19135_02 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LE1RD_---0RB_1RB0LE_1RG0RD_1RE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19135_03 : ~halts (TM_from_str "1RB0RF_1LC1RB_0LD0LB_0RE0RG_1RF0RC_0LA1RD_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C D [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19135_04 : ~halts (TM_from_str "1RB0RF_1LC1RB_0LE0LD_1LC1RE_1LF1LG_1RA0LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0RE0RD_1RC1LE_1RF1RG_1LA0RC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [0] [1] [0] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19135_05 : ~halts (TM_from_str "1RB0RF_1LC1RB_0LE1LD_1LC0LC_1LF0RF_1LG1RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0RE1RD_1RC0RC_1RF0LF_1RG1LA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19135_06 : ~halts (TM_from_str "1RB0RF_1LC1RB_0LE1LD_1LC0LC_1LF1LG_1RA1RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0RE1RD_1RC0RC_1RF1RG_1LA1LA_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19135_07 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LE0LD_1LC1RC_1RA0LC_1RA1RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RE0RD_1RC1LC_1LA0RC_1LA1LG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [0] [1] [0] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19135_08 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LE1LD_0LB0LC_1LF0RG_1RE0LB_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RE1RD_0RB0RC_1RF0LG_1LE0RB_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19135_09 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LE1LD_1LC0LC_1LF0RF_0LG1RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RE1RD_1RC0RC_1RF0LF_0RG1LA_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19135_10 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LE1LD_1LC0LC_1LF0RF_1LG1RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RE1RD_1RC0RC_1RF0LF_1RG1LA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19135_11 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LE1LD_1LC0LC_1LF1LG_1RA1RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RE1RD_1RC0RC_1RF1RG_1LA1LA_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19135_12 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LF1LD_1RE0LC_0LG1RA_0LA0LE_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RF1RD_1LE0RC_0RG1LA_0RA0RE_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19135_13 : ~halts (TM_from_str "1RB0RF_1LC1RB_1RA1LD_0LE0LC_0LF0LG_0RB0LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1LA1RD_0RE0RC_0RF0RG_0LB0RE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19135_14 : ~halts (TM_from_str "1RB0RF_1LC1RB_1RA1LD_0LE0LC_0LF0LG_0RB0LE_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1LA1RD_0RE0RC_0RF0RG_0LB0RE_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
