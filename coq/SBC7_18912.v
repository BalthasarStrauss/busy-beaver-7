(* SBC7_18912.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18912) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18912_00 : ~halts (TM_from_str "1RB0RC_1LC0LB_1RE0LD_1LB1RF_1LB0RD_0LA0RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RB_1LE0RD_1RB1LF_1RB0LD_0RA0LG_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18912_01 : ~halts (TM_from_str "1RB0RC_1LC0LB_1RE0LD_1LB1RF_1LB0RD_0LA1RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RB_1LE0RD_1RB1LF_1RB0LD_0RA1LG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18912_02 : ~halts (TM_from_str "1RB0RC_1LC0LB_1RE0LD_1LB1RF_1LB0RD_0LA1RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RB_1LE0RD_1RB1LF_1RB0LD_0RA1LG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18912_03 : ~halts (TM_from_str "1RB0RC_1LC0LC_0LE1RD_0RF0LB_1RD1LF_1LC1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RC_0RE1LD_0LF0RB_1LD1RF_1RC1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18912_04 : ~halts (TM_from_str "1RB0RC_1LC0LC_0RE1RD_0RE1LA_1LF1RG_0LB---_1RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B E A [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18912_05 : ~halts (TM_from_str "1RB0RC_1LC0LC_0RF1LD_0LE0RA_1RC1RG_1LD1RE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18912_06 : ~halts (TM_from_str "1RB0RC_1LC0LE_1RB0LD_1LB1LG_0LC1RF_0RA1LF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RE_1LB0RD_1RB1RG_0RC1LF_0LA1RF_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18912_07 : ~halts (TM_from_str "1RB0RC_1LC0LF_0RE0LD_1LE0LG_1LF0RF_1LA1RC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RF_0LE0RD_1RE0RG_1RF0LF_1RA1LC_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18912_08 : ~halts (TM_from_str "1RB0RC_1LC0LF_0RE0LD_1LE1LG_1LF0RF_1LA1RC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RF_0LE0RD_1RE1RG_1RF0LF_1RA1LC_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18912_09 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RE0LD_1LB1LG_0RA0LF_0LC1RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RF_1LE0RD_1RB1RG_0LA0RF_0RC1LE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18912_10 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RE0LD_1LB1LG_0RA0LF_0LC1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RF_1LE0RD_1RB1RG_0LA0RF_0RC1LG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18912_11 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RE0LD_1LB1LG_0RC0LF_0LC1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RF_1LE0RD_1RB1RG_0LC0RF_0RC1LG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=- *)
Lemma sbc7_18912_12 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RF1RD_1LE1LA_1LB0LD_---1RG_1LF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A C [1] [1] [0;1;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=- *)
Lemma sbc7_18912_13 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RF1RD_1LE1LA_1LB0LD_---1RG_1RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A C [1] [1] [0;1;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=- *)
Lemma sbc7_18912_14 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RF1RD_1LE1LA_1LB0LD_---1RG_1RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A C [1] [1] [0;1;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.
