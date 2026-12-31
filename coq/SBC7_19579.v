(* SBC7_19579.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19579) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19579_00 : ~halts (TM_from_str "1RB1LD_0RC1LF_1LD1RE_0LA0RG_1RB1RD_0RF0RB_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19579_01 : ~halts (TM_from_str "1RB1LD_0RC1LF_1LD1RE_0LA1RE_1RB0LA_---0RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19579_02 : ~halts (TM_from_str "1RB1LD_0RC1LF_1LD1RE_0LA1RE_1RB0LA_0RC0RG_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19579_03 : ~halts (TM_from_str "1RB1LD_0RC1LF_1LD1RE_0LA1RG_1RB1RD_0RC0RF_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19579_04 : ~halts (TM_from_str "1RB1LD_0RC1LF_1LD1RE_0LA1RG_1RB1RD_0RF0RB_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19579_05 : ~halts (TM_from_str "1RB1LD_0RC1LF_1LD1RE_0LE0RG_1RB0LB_0RA0RD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_19579_06 : ~halts (TM_from_str "1RB1LD_0RC1LF_1LD1RE_1RC1RB_0RD0LB_---0LG_0LA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C D [0] [0] [1;0] [0] [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19579_07 : ~halts (TM_from_str "1RB1LD_0RC1LG_0LD1RE_0LA0RB_0RF0LA_1RA1RC_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19579_08 : ~halts (TM_from_str "1RB1LD_0RC1LG_0LD1RE_0LA1LD_0RF0LA_1RA0RB_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19579_09 : ~halts (TM_from_str "1RB1LD_0RC1LG_0LD1RE_0LA1LD_0RF0LD_1RA0RB_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_19579_10 : ~halts (TM_from_str "1RB1LD_0RC1LG_0RD1RF_1LE1LB_0LA0RA_0RD0LE_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RG_0LD1LF_1RE1RB_0RA0LA_0LD0RE_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E D [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19579_11 : ~halts (TM_from_str "1RB1LD_0RC1LG_1LD1RE_0LA0RB_0RF0LA_1RC1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19579_12 : ~halts (TM_from_str "1RB1LD_0RC1LG_1LD1RE_0LA1RB_0RF0LA_1RC0RB_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19579_13 : ~halts (TM_from_str "1RB1LD_0RC1RA_1LD0RD_0LE0LF_1RB1LC_0RA0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LA_1RD0LD_0RE0RF_1LB1RC_0LA0RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19579_14 : ~halts (TM_from_str "1RB1LD_0RC1RA_1LD0RD_0LE0LF_1RB1LC_0RE0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LA_1RD0LD_0RE0RF_1LB1RC_0LE0RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
