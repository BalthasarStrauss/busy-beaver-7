(* SBC7_20226.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20226) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_20226_00 : ~halts (TM_from_str "1RB1RE_0RC1LF_1RD---_1LE1LA_1RF0LB_1LD0RG_1RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F E A [1] [1] [0;1;1] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_20226_01 : ~halts (TM_from_str "1RB1RE_0RC1LG_1LD0RE_0LA0LB_0LF1RB_0RD1LC_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RG_1RD0LE_0RA0RB_0RF1LB_0LD1RC_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_20226_02 : ~halts (TM_from_str "1RB1RE_0RC1LG_1LD0RE_0LA0LB_0LF1RB_1RB1LC_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RG_1RD0LE_0RA0RB_0RF1LB_1LB1RC_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_20226_03 : ~halts (TM_from_str "1RB1RE_0RC1LG_1LD0RF_0LA0LB_0LE1LC_0LA1RB_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RG_1RD0LF_0RA0RB_0RE1RC_0RA1LB_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20226_04 : ~halts (TM_from_str "1RB1RE_0RC1LG_1LD1RA_0LA---_0LE0LF_0RC1LD_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20226_05 : ~halts (TM_from_str "1RB1RE_0RC1LG_1LD1RA_0LA---_0LE0LF_0RC1LD_0RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20226_06 : ~halts (TM_from_str "1RB1RE_0RC1LG_1LD1RA_0LA0LF_0LD---_0RC1LD_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20226_07 : ~halts (TM_from_str "1RB1RE_0RC1LG_1LD1RA_0LA0LF_0LD---_0RC1LD_0RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20226_08 : ~halts (TM_from_str "1RB1RE_0RC1LG_1LD1RA_0LA0LF_0LD0RB_0RC1LD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20226_09 : ~halts (TM_from_str "1RB1RE_0RC1LG_1LD1RA_0LA0RB_0LE0LF_0RC1LD_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20226_10 : ~halts (TM_from_str "1RB1RE_0RC1LG_1LD1RA_0LA0RB_0LF---_---0LB_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20226_11 : ~halts (TM_from_str "1RB1RE_0RC1LG_1LD1RA_0LA0RB_0LF---_0LB0RE_0LF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20226_12 : ~halts (TM_from_str "1RB1RE_0RC1LG_1LD1RA_0LA0RB_0LF---_0LB0RG_0LF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20226_13 : ~halts (TM_from_str "1RB1RE_0RC1LG_1LD1RA_0LA0RE_0LF---_0RB0LB_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20226_14 : ~halts (TM_from_str "1RB1RE_0RC1LG_1LD1RA_0LA0RF_0LF---_0RC0LB_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
