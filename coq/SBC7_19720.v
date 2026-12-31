(* SBC7_19720.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19720) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19720_00 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1RA_0LA1RE_0LA0RF_0RG0LC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19720_01 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1RA_0LA1RE_0LA0RF_1RG0LC_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19720_02 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1RA_0LA1RE_0LA0RF_1RG0LC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19720_03 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1RA_0LA1RE_0RF0RG_---0LB_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_19720_04 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1RA_0LA1RE_0RF0RG_---1LD_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [1] [0] [0;1] [0] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19720_05 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1RA_0LA1RE_0RF0RG_---1LD_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19720_06 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1RA_0LA1RF_0RD0RG_1LC0RE_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19720_07 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1RA_0LA1RG_0LA0RF_---0LC_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19720_08 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1RA_0LA1RG_0LA0RF_---0LC_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_19720_09 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1RA_0LA1RG_0LA0RF_0RD0LC_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [1] [0] [0;1] [0] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19720_10 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1RA_0LA1RG_0LA0RF_0RE0LC_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19720_11 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1RA_0LA1RG_0LA0RF_1LD0LF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19720_12 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1RA_0LA1RG_0LA0RF_1RB0LC_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19720_13 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1RA_0LA1RG_0RE0RF_0LC0LC_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19720_14 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1RB_0LA0RG_1RA0LF_1LC0LD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD1LB_0RA0LG_1LA0RF_1RC0RD_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
