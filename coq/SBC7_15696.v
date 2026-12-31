(* SBC7_15696.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15696) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_15696_00 : ~halts (TM_from_str "1RB1LD_0RC0LA_1RD1LC_0LE0LG_0LA1LF_1LA---_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RA_1LD1RC_0RE0RG_0RA1RF_1RA---_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E A [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_15696_01 : ~halts (TM_from_str "1RB1LD_0RC0LA_1RD1RB_0LE0RG_0LA1LF_1LA---_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RA_1LD1LB_0RE0LG_0RA1RF_1RA---_1RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15696_02 : ~halts (TM_from_str "1RB1LD_0RC0LB_0LD0RG_1LE0RB_1RC1LF_1RA1RD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15696_03 : ~halts (TM_from_str "1RB1LD_0RC0LB_0RD0LB_1LE1RG_0LF---_0LA0LE_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RB_0LD0RB_1RE1LG_0RF---_0RA0RE_0LC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_15696_04 : ~halts (TM_from_str "1RB1LD_0RC0LB_0RD0LE_1LE0RG_0LF---_0LA1LA_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RB_0LD0RE_1RE0LG_0RF---_0RA1RA_0RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G A D [0] [1] [0;0;1] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=101110 d1=110110 d1a=11 *)
Lemma sbc7_15696_05 : ~halts (TM_from_str "1RB1LD_0RC0LB_0RD1RA_1LE0RG_1LF---_0LA0LE_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RB_0LD1LA_1RE0LG_1RF---_0RA0RE_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A F [0] [0] [1;0;0] [0] [1;0;1;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=101110 d1=110110 d1a=11 *)
Lemma sbc7_15696_06 : ~halts (TM_from_str "1RB1LD_0RC0LB_0RD1RA_1LE0RG_1LF---_0LA0LE_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RB_0LD1LA_1RE0LG_1RF---_0RA0RE_0RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A F [0] [0] [1;0;0] [0] [1;0;1;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=101110 d1=110110 d1a=11 *)
Lemma sbc7_15696_07 : ~halts (TM_from_str "1RB1LD_0RC0LB_0RD1RA_1LE0RG_1LF1LD_0LA0LE_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RB_0LD1LA_1RE0LG_1RF1RD_0RA0RE_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A F [0] [0] [1;0;0] [0] [1;0;1;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15696_08 : ~halts (TM_from_str "1RB1LD_0RC0LB_1LD1RE_0LA0LF_0RF---_1RG0RB_1RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15696_09 : ~halts (TM_from_str "1RB1LD_0RC0LB_1LD1RE_0LA0RF_0RD0RG_0RC0LC_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15696_10 : ~halts (TM_from_str "1RB1LD_0RC0LB_1LD1RE_0LA0RF_0RD1RG_0RC0LC_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15696_11 : ~halts (TM_from_str "1RB1LD_0RC0LB_1LD1RE_0LA0RF_0RD1RG_0RC0LG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15696_12 : ~halts (TM_from_str "1RB1LD_0RC0LB_1LD1RE_0LA0RG_0RF---_1RA0RB_0LF1LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15696_13 : ~halts (TM_from_str "1RB1LD_0RC0LB_1LD1RE_0LA0RG_0RF---_1RA0RB_1LA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15696_14 : ~halts (TM_from_str "1RB1LD_0RC0LB_1LD1RE_0LA1LB_0RF0LB_0LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
