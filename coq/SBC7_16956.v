(* SBC7_16956.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16956) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16956_00 : ~halts (TM_from_str "1RB1RE_0RC0LA_0RD1RG_1LA0RG_0RF0LE_1LD1RC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_16956_01 : ~halts (TM_from_str "1RB1RE_0RC0LA_1LD---_0LE0LA_0RG0LF_1LD1RB_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G E [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_16956_02 : ~halts (TM_from_str "1RB1RE_0RC0LA_1LD---_0LE0RG_0RG0LF_1LD1RB_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G E [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_16956_03 : ~halts (TM_from_str "1RB1RE_0RC0LA_1LD---_0LE1LF_0RG0LF_1LD1RB_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G E [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16956_04 : ~halts (TM_from_str "1RB1RE_0RC0LA_1LD---_1LA0RE_0RF0LE_0LB1RG_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16956_05 : ~halts (TM_from_str "1RB1RE_0RC0LA_1LD---_1LA0RE_0RF0LE_1LD1RG_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_16956_06 : ~halts (TM_from_str "1RB1RE_0RC0LA_1LD0RG_0LE0LA_0RF0LC_1RA0RF_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_16956_07 : ~halts (TM_from_str "1RB1RE_0RC0LA_1LD0RG_0LE0RF_0RF0LC_1RA0RF_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_16956_08 : ~halts (TM_from_str "1RB1RE_0RC0LA_1LD1RB_0LE0LG_0RF0LC_1RA0RF_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_16956_09 : ~halts (TM_from_str "1RB1RE_0RC0LA_1LD1RB_0LE0RG_0RF0LC_1RA0RD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_16956_10 : ~halts (TM_from_str "1RB1RE_0RC0LA_1LD1RB_0LE1LG_0RF0LC_1RA0RF_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_16956_11 : ~halts (TM_from_str "1RB1RE_0RC0LA_1LD1RB_0LE1LG_0RF0LC_1RA0RF_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_16956_12 : ~halts (TM_from_str "1RB1RE_0RC0LA_1LD1RB_0LE1LG_0RF0LC_1RA0RF_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16956_13 : ~halts (TM_from_str "1RB1RE_0RC0LA_1LD1RF_1LA---_0RC0LE_0RG0RD_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16956_14 : ~halts (TM_from_str "1RB1RE_0RC0LA_1LD1RF_1LA---_0RC0LE_0RG0RD_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
