(* SBC7_19253.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19253) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_19253_00 : ~halts (TM_from_str "1RB0RG_1LC1LG_---0LD_0RD1RE_1LF0LB_1LA1LE_1RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RG_---0RD_0LD1LE_1RF0RB_1RA1RE_1LA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A B E [1] [0] [0;1;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_19253_01 : ~halts (TM_from_str "1RB0RG_1LC1LG_0LE0LD_0LE---_1RF1LB_0RA0LB_0LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RG_0RE0RD_0RE---_1LF1RB_0LA0RB_0RE1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19253_02 : ~halts (TM_from_str "1RB0RG_1LC1RA_---0LD_1LA1LE_1LG0LF_1LD0LC_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_---0RD_1RA1RE_1RG0RF_1RD0RC_1LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_19253_03 : ~halts (TM_from_str "1RB0RG_1LC1RA_---0LD_1RA1LE_1LF0LC_1LD1LD_0LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_---0RD_1LA1RE_1RF0RC_1RD1RD_0RD0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [1] [0] [0;1;0] [1;1;0] [1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19253_04 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RF0LD_1LA1LE_---0LF_1LD0LC_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LF0RD_1RA1RE_---0RF_1RD0RC_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D F [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19253_05 : ~halts (TM_from_str "1RB0RG_1LC1RB_0LD1LD_0LE0LC_0LF0RF_1RG---_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0RD1RD_0RE0RC_0RF0LF_1LG---_0LF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19253_06 : ~halts (TM_from_str "1RB0RG_1LC1RB_0LF1LD_0RE0LC_0RA0LB_1RE1LE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0RF1RD_0LE0RC_0LA0RB_1LE1RE_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19253_07 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LE1LD_1LB0LC_1LF---_0RA0RA_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RE1RD_1RB0RC_1RF---_0LA0LA_0RA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19253_08 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LE1LD_1LB0LC_1LF---_0RA0RA_0LG1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RE1RD_1RB0RC_1RF---_0LA0LA_0RG1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19253_09 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LF1LD_1RE0LC_0RA1LB_0LD0LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RF1RD_1LE0RC_0LA1RB_0RD0RG_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19253_10 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LF1LD_1RE0LC_0RA1RB_0LD0LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RF1RD_1LE0RC_0LA1LB_0RD0RG_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19253_11 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LG1LD_0LE0LC_1LF0RD_1RA0LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RG1RD_0RE0RC_1RF0LD_1LA0RD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19253_12 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LG1LD_0LE0LC_1LF1LF_1RA0LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RG1RD_0RE0RC_1RF1RF_1LA0RD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_19253_13 : ~halts (TM_from_str "1RB0RG_1LC1RB_1RD0LD_0LB0RE_1RF0RB_1RA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D A [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19253_14 : ~halts (TM_from_str "1RB0RG_1LC1RC_0RA0LD_0LE0LF_1RF0LF_1RA1RB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.
