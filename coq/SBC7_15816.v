(* SBC7_15816.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15816) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15816_00 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LA0RE_1RF0LE_0LB0RD_---0RA_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_0RA0LE_1LF0RE_0RB0LD_---0LA_1RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15816_01 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LA0RE_1RF0LE_0LB0RD_---0RA_1LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_0RA0LE_1LF0RE_0RB0LD_---0LA_1RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15816_02 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LA0RE_1RF0LE_0LB0RD_---0RA_1LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_0RA0LE_1LF0RE_0RB0LD_---0LA_1RE1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15816_03 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LA1LA_0RF1RE_1LA0RF_0RB0LE_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15816_04 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LA1LD_1RF0LE_0LB0RD_---0RA_1LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_0RA1RD_1LF0RE_0RB0LD_---0LA_1RE1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15816_05 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LA1RC_1RF0LE_0LB0RD_---0RA_1LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_0RA1LC_1LF0RE_0RB0LD_---0LA_1RE1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15816_06 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LD---_0LF1RE_0LF0RA_1RA1LF_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_15816_07 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LD0RA_0RB1RE_1LF0LC_1RC0LE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15816_08 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LD0RA_0RF1RE_1LA0LF_1LB0LC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_15816_09 : ~halts (TM_from_str "1RB1LD_1RC0RG_0RD0RB_1RE0LF_1LD1RE_1LA1RC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F F C [0] [0] [1;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [1;1;0;1;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15816_10 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA---_0RG0LE_0RF0LD_1LC0RD_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A G F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15816_11 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0LE_0LF0LA_0RA1RB_1LA0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA0RE_0RF0RA_0LA1LB_1RA0RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15816_12 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0LE_0LF0LA_0RC1RB_0LC---_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA0RE_0RF0RA_0LC1LB_0RC---_0LG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15816_13 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0LE_0LF0LA_0RC1RB_1LC---_0RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA0RE_0RF0RA_0LC1LB_1RC---_0LE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15816_14 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0LE_0LF0LA_0RE1RB_0LC---_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA0RE_0RF0RA_0LE1LB_0RC---_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
