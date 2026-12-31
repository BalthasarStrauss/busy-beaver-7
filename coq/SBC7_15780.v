(* SBC7_15780.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15780) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15780_00 : ~halts (TM_from_str "1RB1LD_1LC0RG_0RE1LD_0RE1RF_0RB0LF_1LA0RE_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15780_01 : ~halts (TM_from_str "1RB1LD_1LC0RG_0RF0RD_0RF1RE_1LA0RF_0RB0LE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15780_02 : ~halts (TM_from_str "1RB1LD_1LC0RG_0RF0RD_0RF1RE_1LA0RF_0RB0LE_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15780_03 : ~halts (TM_from_str "1RB1LD_1LC0RG_0RF1RA_0RF1RE_1LA0RF_0RB0LE_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15780_04 : ~halts (TM_from_str "1RB1LD_1LC0RG_0RF1RD_0RF1RE_1LA0LC_0RB0LE_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15780_05 : ~halts (TM_from_str "1RB1LD_1LC0RG_0RF1RD_0RF1RE_1LA0RF_0RB0LE_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15780_06 : ~halts (TM_from_str "1RB1LD_1LC0RG_1LA1LD_1RE---_1LB0LF_0LA1LE_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LG_1RA1RD_1LE---_1RB0RF_0RA1RE_1LB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G E A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15780_07 : ~halts (TM_from_str "1RB1LD_1LC0RG_1LA1RC_0LE0LA_0LF---_0LC0LC_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LG_1RA1LC_0RE0RA_0RF---_0RC0RC_0LG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_15780_08 : ~halts (TM_from_str "1RB1LD_1LC0RG_1LE1LD_0LB---_1LF1RB_0RE0LA_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LG_1RE1RD_0RB---_1RF1LB_0LE0RA_1LF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15780_09 : ~halts (TM_from_str "1RB1LD_1LC0RG_1LF1RA_---0LE_1LB1LG_1LA1RF_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LG_1RF1LA_---0RE_1RB1RG_1RA1LF_1RC1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15780_10 : ~halts (TM_from_str "1RB1LD_1LC0RG_1LG0LD_0RE---_0LF1LA_0LC0RA_0RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LG_1RG0RD_0LE---_0RF1RA_0RC0LA_0LA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15780_11 : ~halts (TM_from_str "1RB1LD_1LC0RG_1RA0LD_0RE1RF_0LB---_0LC0RA_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15780_12 : ~halts (TM_from_str "1RB1LD_1LC0RG_1RE0LD_1LC0RE_0LC0RF_1RB---_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15780_13 : ~halts (TM_from_str "1RB1LD_1LC0RG_1RF0LD_0RE0LB_1RA---_0LC0RA_0RF1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15780_14 : ~halts (TM_from_str "1RB1LD_1LC0RG_1RF1RA_0RE0LD_0LB---_0LC0RA_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
