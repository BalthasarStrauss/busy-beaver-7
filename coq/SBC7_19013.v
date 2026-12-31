(* SBC7_19013.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19013) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19013_00 : ~halts (TM_from_str "1RB0RE_0RC1LD_1LD1RA_0LA1RF_0LF0RG_0LB1LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19013_01 : ~halts (TM_from_str "1RB0RE_0RC1LD_1LD1RA_0LA1RF_0LF0RG_0LB1LE_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19013_02 : ~halts (TM_from_str "1RB0RE_0RC1LD_1LD1RA_0LA1RG_0LF---_0LB0RG_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19013_03 : ~halts (TM_from_str "1RB0RE_0RC1LD_1LD1RE_0LE1RA_1RF0LB_0LF1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19013_04 : ~halts (TM_from_str "1RB0RE_0RC1LD_1LD1RF_0LE---_0RG0LF_1RE0LB_0LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G F [0] [1] [0;0;1] [1] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19013_05 : ~halts (TM_from_str "1RB0RE_0RC1LD_1LD1RG_0LA0RF_0LF---_0LB0RB_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19013_06 : ~halts (TM_from_str "1RB0RE_0RC1LD_1LD1RG_0LA0RF_0LF---_0LG0RA_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19013_07 : ~halts (TM_from_str "1RB0RE_0RC1LD_1LD1RG_1LA0LE_1LF0LD_1RF0RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1RD_1RD1LG_1RA0RE_1RF0RD_1LF0LA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19013_08 : ~halts (TM_from_str "1RB0RE_0RC1LD_1LD1RG_1RE0RA_0RC1LF_---0LG_1RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_19013_09 : ~halts (TM_from_str "1RB0RE_0RC1LE_0LD1RF_1LB0LB_0LD0LG_0RA0LB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1RE_0RD1LF_1RB0RB_0RD0RG_0LA0RB_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_19013_10 : ~halts (TM_from_str "1RB0RE_0RC1LE_0LD1RF_1LB0LB_0LD0LG_0RA1RC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1RE_0RD1LF_1RB0RB_0RD0RG_0LA1LC_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_19013_11 : ~halts (TM_from_str "1RB0RE_0RC1LE_0LD1RF_1LB0LB_0LD0LG_0RA1RE_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1RE_0RD1LF_1RB0RB_0RD0RG_0LA1LE_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19013_12 : ~halts (TM_from_str "1RB0RE_0RC1LE_1LD0RG_0LA0LB_0LF0LC_1LC---_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1RE_1RD0LG_0RA0RB_0RF0RC_1RC---_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19013_13 : ~halts (TM_from_str "1RB0RE_0RC1LE_1LD1RA_0LA---_0LF0RG_0LB0RE_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19013_14 : ~halts (TM_from_str "1RB0RE_0RC1LE_1LD1RA_0LA0RC_0LF0RG_0LB1LD_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat B A B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
