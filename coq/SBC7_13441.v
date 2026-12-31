(* SBC7_13441.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13441) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_13441_00 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD1RF_0RB0RD_1LE0LF_0LA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_13441_01 : ~halts (TM_from_str "1RB0LC_0RC1RE_1RD0LB_1LE1RA_0RG1LF_0LA0RF_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F A [0] [0] [0;1;1] [0] [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_13441_02 : ~halts (TM_from_str "1RB0LC_0RC1RE_1RD0LG_1LE0LA_0LF0LF_1LB1LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LE_1LD0RG_1RE0RA_0RF0RF_1RB1RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_13441_03 : ~halts (TM_from_str "1RB0LC_0RC1RE_1RD0LG_1LE1RA_---1LF_0LA0RF_0RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F A [0] [0] [0;1;1] [0] [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_13441_04 : ~halts (TM_from_str "1RB0LC_0RC1RE_1RD0LG_1LE1RA_---1LF_0LA0RF_0RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F A [0] [0] [0;1;1] [0] [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_13441_05 : ~halts (TM_from_str "1RB0LC_0RC1RE_1RD0LG_1LE1RA_---1LF_0LA0RF_0RC1LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F A [0] [0] [0;1;1] [0] [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_13441_06 : ~halts (TM_from_str "1RB0LC_0RC1RE_1RD0LG_1LE1RA_---1LF_0LA0RF_0RC1LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F A [0] [0] [0;1;1] [0] [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_13441_07 : ~halts (TM_from_str "1RB0LC_0RC1RE_1RD1LE_1LE1RA_0RG1LF_0LA0RF_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F A [0] [0] [0;1;1] [0] [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_13441_08 : ~halts (TM_from_str "1RB0LC_0RC1RF_1LD0LG_0LE0RC_0RA1LE_1RG---_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_13441_09 : ~halts (TM_from_str "1RB0LC_0RC1RF_1LD0LG_0LE0RD_0RA1LE_1RG---_0RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_13441_10 : ~halts (TM_from_str "1RB0LC_0RC1RF_1LD0RA_0LE0RB_1LB1LE_0LD1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_13441_11 : ~halts (TM_from_str "1RB0LC_0RC1RF_1LD0RA_0LE0RG_1LB1LE_0LD1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_13441_12 : ~halts (TM_from_str "1RB0LC_0RC1RF_1LD0RF_0LE0LC_0RA0LC_1RG---_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_13441_13 : ~halts (TM_from_str "1RB0LC_0RC1RF_1LD0RF_0LE0LC_0RA1LE_1RG---_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13441_14 : ~halts (TM_from_str "1RB0LC_0RC1RF_1LD1RG_0LE0RB_0RF1LD_0LA---_0RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
