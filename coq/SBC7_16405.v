(* SBC7_16405.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16405) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_16405_00 : ~halts (TM_from_str "1RB1LF_0RC1RE_1LD1RG_1RB0RA_1RC0RB_0LB0LA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16405_01 : ~halts (TM_from_str "1RB1LF_0RC1RE_1RD0RD_0LB1RF_0LA---_0LG0RG_1LD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_16405_02 : ~halts (TM_from_str "1RB1LF_0RC1RE_1RD1LC_1LC1RB_0LF0RD_---0LG_1RD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B E [1] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_16405_03 : ~halts (TM_from_str "1RB1LF_0RC1RF_1RD0RB_1LE1RA_---0RA_0LG0LD_0LA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_16405_04 : ~halts (TM_from_str "1RB1LF_0RC1RG_0LD0RA_1LE0LD_1LF1LC_0LA0LD_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LG_0RD0LA_1RE0RD_1RF1RC_0RA0RD_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_16405_05 : ~halts (TM_from_str "1RB1LF_0RC1RG_0LD0RA_1LE0LD_1LF1LC_0LA0LD_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LG_0RD0LA_1RE0RD_1RF1RC_0RA0RD_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_16405_06 : ~halts (TM_from_str "1RB1LF_0RC1RG_0LD0RA_1LE0LD_1LF1LC_0LA0LD_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LG_0RD0LA_1RE0RD_1RF1RC_0RA0RD_---1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_16405_07 : ~halts (TM_from_str "1RB1LF_0RC1RG_0LD0RA_1LE0LD_1LF1LC_0LA0RE_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LG_0RD0LA_1RE0RD_1RF1RC_0RA0LE_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_16405_08 : ~halts (TM_from_str "1RB1LF_0RC1RG_0LD0RA_1LE0LD_1LF1LC_0LA0RE_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LG_0RD0LA_1RE0RD_1RF1RC_0RA0LE_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_16405_09 : ~halts (TM_from_str "1RB1LF_0RC1RG_0LD0RA_1LE0LD_1LF1LC_0LA0RE_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LG_0RD0LA_1RE0RD_1RF1RC_0RA0LE_---1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_16405_10 : ~halts (TM_from_str "1RB1LF_0RC1RG_0LD0RA_1LE0LD_1LF1LC_0LA1RG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LG_0RD0LA_1RE0RD_1RF1RC_0RA1LG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_16405_11 : ~halts (TM_from_str "1RB1LF_0RC1RG_1LD0RG_0LE0LC_0RA1LF_1RA0RD_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D G [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_16405_12 : ~halts (TM_from_str "1RB1LF_1LB0LC_1RD0LA_0RE0RF_0LA1RC_0LC1RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_16405_13 : ~halts (TM_from_str "1RB1LF_1LB0LC_1RD0LA_0RE0RF_1LF1RC_0LC1RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16405_14 : ~halts (TM_from_str "1RB1LF_1LB0LC_1RD0LA_0RE0RG_0LA1RC_0LC0RB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
