(* SBC7_15671.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15671) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15671_00 : ~halts (TM_from_str "1RB1LD_0LC0RD_1RD0LD_0RE1RG_1LB1RF_0RB0LC_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15671_01 : ~halts (TM_from_str "1RB1LD_0LC0RD_1RG0LD_0LE1LF_1RF1LB_0RB---_1LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LD_1LG0RD_0RE1RF_1LF1RB_0LB---_1RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15671_02 : ~halts (TM_from_str "1RB1LD_0LC0RE_0LA1RD_1LB0LG_1LC1RF_0RE1RC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LE_0RA1LD_1RB0RG_1RC1LF_0LE1LC_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15671_03 : ~halts (TM_from_str "1RB1LD_0LC0RE_1LA0RD_0RB0RF_1RC1LB_0LB0RG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15671_04 : ~halts (TM_from_str "1RB1LD_0LC0RE_1LA0RD_0RB0RF_1RC1LB_0LB0RG_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15671_05 : ~halts (TM_from_str "1RB1LD_0LC0RE_1LA0RD_0RB0RF_1RC1LB_0LB1RG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15671_06 : ~halts (TM_from_str "1RB1LD_0LC0RE_1LA0RD_0RB0RF_1RC1LF_0LD1RG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15671_07 : ~halts (TM_from_str "1RB1LD_0LC0RE_1LA0RD_0RB1RF_1RC1LB_0LG0RG_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15671_08 : ~halts (TM_from_str "1RB1LD_0LC0RE_1LA0RD_0RE0LE_1LF1RG_0LG---_0RC1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15671_09 : ~halts (TM_from_str "1RB1LD_0LC0RE_1LA1LD_1RE1RF_1RC1LF_---0RG_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=101 d1=100 d1a=- *)
Lemma sbc7_15671_10 : ~halts (TM_from_str "1RB1LD_0LC0RE_1LA1RC_1LB0RG_1RF1RG_1RA1RE_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E F [0] [1] [1] [1] [1;0;1] [1;0;0] [1;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15671_11 : ~halts (TM_from_str "1RB1LD_0LC0RE_1RE1LD_0LC1LE_0RF---_1LB1RG_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15671_12 : ~halts (TM_from_str "1RB1LD_0LC0RE_1RE1LD_0LC1LE_0RF---_1LD1RG_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15671_13 : ~halts (TM_from_str "1RB1LD_0LC0RE_1RF0LD_0LE---_0RC1LB_1LG0RF_0RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LE_1LF0RD_0RE---_0LC1RB_1RG0LF_0LA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_15671_14 : ~halts (TM_from_str "1RB1LD_0LC0RF_0RG1RD_0LE0RD_1LA0LE_1RC---_1RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LF_0LG1LD_0RE0LD_1RA0RE_1LC---_1LB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E A [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.
