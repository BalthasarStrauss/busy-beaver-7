(* SBC7_17025.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17025) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_17025_00 : ~halts (TM_from_str "1RB1RE_0RC0RG_0LD0RF_1LE---_0LG0RC_1LC0RA_1LA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [1] [1] [0;1;1] [1] [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17025_01 : ~halts (TM_from_str "1RB1RE_0RC0RG_0LD1LC_1LA0RA_1RC1LF_---0LG_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LG_0RD1RC_1RA0LA_1LC1RF_---0RG_1RD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_17025_02 : ~halts (TM_from_str "1RB1RE_0RC0RG_0LD1RA_0LA0LE_0RF0LB_1LD1LC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17025_03 : ~halts (TM_from_str "1RB1RE_0RC0RG_0RD0RB_1LE1RA_0LF---_0LA0LG_0LB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17025_04 : ~halts (TM_from_str "1RB1RE_0RC0RG_0RD0RB_1LE1RA_0LF---_0LA0LG_0LB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17025_05 : ~halts (TM_from_str "1RB1RE_0RC0RG_0RD0RB_1LE1RA_0LF---_0LA0LG_0LB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17025_06 : ~halts (TM_from_str "1RB1RE_0RC0RG_0RD0RB_1LE1RA_0LF---_0LA1LG_0LF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17025_07 : ~halts (TM_from_str "1RB1RE_0RC0RG_0RD0RB_1LE1RA_0LF0LF_0LA1LA_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17025_08 : ~halts (TM_from_str "1RB1RE_0RC0RG_0RD0RB_1LE1RA_0LF1RB_0LA1LE_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17025_09 : ~halts (TM_from_str "1RB1RE_0RC0RG_0RD0RB_1LE1RA_0LF1RB_0LA1LE_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_17025_10 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD---_0LE0LA_0RG0LF_1LD1RB_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G E [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_17025_11 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD---_0LE0LE_0LF0RC_1LG1LA_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LG_1RD---_0RE0RE_0RF0LC_1RG1RA_0LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A D F [0] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_17025_12 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD---_0LE0RB_0RG0LF_1LD1RB_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G E [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_17025_13 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD---_0LE0RB_0RG0LF_1LD1RB_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G E [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_17025_14 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD---_0LE0RG_0RG0LF_1LD1RB_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G E [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
