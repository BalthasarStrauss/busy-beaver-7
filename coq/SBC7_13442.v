(* SBC7_13442.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13442) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_13442_00 : ~halts (TM_from_str "1RB0LC_0RC1RF_1RD0LB_0RE1RA_0LF---_1LF1LG_0LA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [1;1;0] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_13442_01 : ~halts (TM_from_str "1RB0LC_0RC1RF_1RD0LB_1RE1RA_0LC---_1LF1LG_0LA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [1;1;0] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_13442_02 : ~halts (TM_from_str "1RB0LC_0RC1RG_1LD0RA_0LE0RB_1LF1LE_0RC1RF_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13442_03 : ~halts (TM_from_str "1RB0LC_0RC1RG_1LD0RA_0LE0RC_0LF0LD_1RF1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G A [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_13442_04 : ~halts (TM_from_str "1RB0LC_0RC1RG_1LD0RA_0LE0RF_1LF1LE_0RC1RF_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_13442_05 : ~halts (TM_from_str "1RB0LC_0RC1RG_1LD0RA_1LE1LE_0LF0RA_1RF1RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [1] [1;0] [1] [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_13442_06 : ~halts (TM_from_str "1RB0LC_0RC1RG_1LD0RG_0LE0LC_0RA0LF_1LA1RE_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_13442_07 : ~halts (TM_from_str "1RB0LC_0RC1RG_1LD0RG_0LE0LC_0RA0LF_1LD1RE_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [1] [0] [0;0] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_13442_08 : ~halts (TM_from_str "1RB0LC_0RC1RG_1LD0RG_0LE0LC_0RA1LF_0RA0RA_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [1] [0] [0;0] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_13442_09 : ~halts (TM_from_str "1RB0LC_0RC1RG_1LD0RG_0LE0LC_0RA1LF_0RA0RD_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D G [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13442_10 : ~halts (TM_from_str "1RB0LC_0RC1RG_1LD1RE_0LE---_0RF0LB_0LA0RB_1LG0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13442_11 : ~halts (TM_from_str "1RB0LC_0RC1RG_1LD1RE_0LE---_0RG1LF_0LE0RB_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13442_12 : ~halts (TM_from_str "1RB0LC_0RC1RG_1LD1RE_0RE1RF_1RB1LF_0LE0RA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13442_13 : ~halts (TM_from_str "1RB0LC_0RC1RG_1LD1RE_0RE1RF_1RB1LF_0LE0RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_13442_14 : ~halts (TM_from_str "1RB0LC_1LA---_0LD0RF_1LE1RD_0RD1LF_1RG0RA_1RC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G C [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.
