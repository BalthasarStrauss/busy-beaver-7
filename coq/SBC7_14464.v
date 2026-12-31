(* SBC7_14464.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14464) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_14464_00 : ~halts (TM_from_str "1RB0RA_0LC0RG_1LD1LC_0LE0LB_1LF1LG_1RD---_0RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC0LG_1RD1RC_0RE0RB_1RF1RG_1LD---_0LA1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B C [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_14464_01 : ~halts (TM_from_str "1RB0RA_0LC0RG_1LD1LC_0LE0LB_1RD1LF_0RA---_1LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC0LG_1RD1RC_0RE0RB_1LD1RF_0LA---_1RG1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B C [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_14464_02 : ~halts (TM_from_str "1RB0RA_0LC0RG_1LD1LC_0LE0LB_1RD1LF_1LE---_0RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC0LG_1RD1RC_0RE0RB_1LD1RF_1RE---_0LA1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B C [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14464_03 : ~halts (TM_from_str "1RB0RA_0LC1LC_1RF0RD_1LE0RG_0LB---_0RG1LD_1RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G A [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14464_04 : ~halts (TM_from_str "1RB0RA_0LC1LD_1LE1RD_0RC0LA_0LF0LG_1RB1LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC1RD_1RE1LD_0LC0RA_0RF0RG_1LB1RC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C G [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14464_05 : ~halts (TM_from_str "1RB0RA_0LC1LD_1LE1RD_0RC0LA_0LF0LG_1RD1LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC1RD_1RE1LD_0LC0RA_0RF0RG_1LD1RC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14464_06 : ~halts (TM_from_str "1RB0RA_0LC1LF_1LG0LD_0RE---_1RF1LC_0RC0LA_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC1RF_1RG0RD_0LE---_1LF1RC_0LC0RA_0RE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14464_07 : ~halts (TM_from_str "1RB0RA_0LC1RA_1RF0LD_0RE1LB_1LB1RC_0RE0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14464_08 : ~halts (TM_from_str "1RB0RA_0LC1RC_0RA1RD_1LE---_0RC0LF_0LG1RE_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A C [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14464_09 : ~halts (TM_from_str "1RB0RA_0LC1RC_0RA1RD_1LE---_0RE0LF_0LG0RE_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A C [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14464_10 : ~halts (TM_from_str "1RB0RA_0LC1RC_0RA1RD_1LE---_0RG0LF_0LG1RE_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A C [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=111010 d1=111011 d1a=111 *)
Lemma sbc7_14464_11 : ~halts (TM_from_str "1RB0RA_0LC1RC_1LE1LD_1RE0LB_1RA1RF_0RE0LG_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E A [0] [0] [1;0;0] [0] [1;1;1;0;1;0] [1;1;1;0;1;1] [1;0;0;1;0;0] [1;1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_14464_12 : ~halts (TM_from_str "1RB0RA_0LC1RD_1LD1RC_1RF1LE_0RC0LB_---0RG_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A G [0] [0] [0;1;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;1;0;1;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_14464_13 : ~halts (TM_from_str "1RB0RA_0LC1RD_1LD1RC_1RF1LE_0RC0LB_---0RG_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A G [0] [0] [0;1;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;1;0;1;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_14464_14 : ~halts (TM_from_str "1RB0RA_0LC1RD_1LF1LD_0LE0RE_1LB1RG_0RA0RB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.
