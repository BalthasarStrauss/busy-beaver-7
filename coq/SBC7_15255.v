(* SBC7_15255.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15255) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15255_00 : ~halts (TM_from_str "1RB1LA_0RC0RE_1LD1RF_0LA0RB_0LC0LC_0RD1RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15255_01 : ~halts (TM_from_str "1RB1LA_0RC0RE_1LD1RF_0LA0RB_0LC0RG_0RD0LA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15255_02 : ~halts (TM_from_str "1RB1LA_0RC0RE_1LD1RF_0LA0RB_0LC0RG_0RD0LB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15255_03 : ~halts (TM_from_str "1RB1LA_0RC0RE_1LD1RF_0LA0RB_0LC0RG_0RD1RD_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_15255_04 : ~halts (TM_from_str "1RB1LA_0RC0RE_1LD1RF_1RE0LA_1LD0LC_0RG---_0LD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [1] [0] [1;0] [0] [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15255_05 : ~halts (TM_from_str "1RB1LA_0RC0RF_0LD0LG_1LE0LB_0RA1LC_0LE0RC_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LF_0RD0RG_1RE0RB_0LA1RC_0RE0LC_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15255_06 : ~halts (TM_from_str "1RB1LA_0RC0RF_0LD0LG_1LE0LB_0RA1LC_0LE1LA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LF_0RD0RG_1RE0RB_0LA1RC_0RE1RA_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15255_07 : ~halts (TM_from_str "1RB1LA_0RC0RF_0LD0LG_1LE0LB_0RA1LC_1RB1LE_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LF_0RD0RG_1RE0RB_0LA1RC_1LB1RE_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15255_08 : ~halts (TM_from_str "1RB1LA_0RC0RG_0RD0RG_1RE0LE_1LD1RF_0LA---_1RC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G C [1] [0] [1] [0] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_15255_09 : ~halts (TM_from_str "1RB1LA_0RC0RG_1LD---_1RD0LE_0LF1RC_1LG1LA_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LG_1RD---_1LD0RE_0RF1LC_1RG1RA_0LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A D F [0] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_15255_10 : ~halts (TM_from_str "1RB1LA_0RC0RG_1RD0RB_1LE1RA_---0LF_0LA0LA_0LD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15255_11 : ~halts (TM_from_str "1RB1LA_0RC1LD_0LD1RE_0LA0RB_0RF0RG_1RA1RC_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15255_12 : ~halts (TM_from_str "1RB1LA_0RC1LD_1LA1LE_0RE0LA_0RF0RG_1RA1RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15255_13 : ~halts (TM_from_str "1RB1LA_0RC1LD_1LA1RD_0RE0LA_0RF0RB_1LC1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A D B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15255_14 : ~halts (TM_from_str "1RB1LA_0RC1LD_1LA1RD_0RE0LA_0RF0RE_1RA1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.
