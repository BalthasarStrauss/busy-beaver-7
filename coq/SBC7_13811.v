(* SBC7_13811.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13811) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13811_00 : ~halts (TM_from_str "1RB0LE_0LC---_1LF0RD_0RE0LF_1LF1RG_0LG0RA_1RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_13811_01 : ~halts (TM_from_str "1RB0LE_0LC---_1LF0RD_1LE1LB_1RF0RA_0LD0RG_0RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC---_1RF0LD_1RE1RB_1LF0LA_0RD0LG_0LC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D F B [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13811_02 : ~halts (TM_from_str "1RB0LE_0LC---_1RA0LD_1LC0LF_0RA1RF_0RG1RD_1RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_13811_03 : ~halts (TM_from_str "1RB0LE_0LC---_1RD0RC_1LE0RG_1RC1LF_0LD0LA_1RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC---_1LD0LC_1RE0LG_1LC1RF_0RD0RA_1LA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_13811_04 : ~halts (TM_from_str "1RB0LE_0LC---_1RD0RC_1LE0RG_1RC1LF_0LD0RC_1RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC---_1LD0LC_1RE0LG_1LC1RF_0RD0LC_1LA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_13811_05 : ~halts (TM_from_str "1RB0LE_0LC---_1RD0RC_1LE0RG_1RC1LF_0LD0RF_1RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC---_1LD0LC_1RE0LG_1LC1RF_0RD0LF_1LA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_13811_06 : ~halts (TM_from_str "1RB0LE_0LC---_1RD0RC_1LE0RG_1RC1LF_0LD1RD_1RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC---_1LD0LC_1RE0LG_1LC1RF_0RD1LD_1LA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_13811_07 : ~halts (TM_from_str "1RB0LE_0LC---_1RD0RC_1LE0RG_1RF1LF_0LD0RC_1RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC---_1LD0LC_1RE0LG_1LF1RF_0RD0LC_1LA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13811_08 : ~halts (TM_from_str "1RB0LE_0LC---_1RE0RD_0RE0LF_1LF1RG_0LG0RA_1RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=010111 d1=001111 d1a=- *)
Lemma sbc7_13811_09 : ~halts (TM_from_str "1RB0LE_0LC---_1RE0RD_1RC1LG_1LF1RA_1RG0LF_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [1] [0;1;0] [1] [0;1;0;1;1;1] [0;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13811_10 : ~halts (TM_from_str "1RB0LE_0LC---_1RE1RD_0LA0RG_0RF1LD_1LB1RC_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_13811_11 : ~halts (TM_from_str "1RB0LE_0LC---_1RF0LD_1LE1LC_0RF1RA_1RG0RB_1LG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_13811_12 : ~halts (TM_from_str "1RB0LE_0LC---_1RF0LD_1LE1LC_0RF1RA_1RG0RB_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_13811_13 : ~halts (TM_from_str "1RB0LE_0LC---_1RF0LD_1LE1LC_0RF1RA_1RG1RF_1LG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_13811_14 : ~halts (TM_from_str "1RB0LE_0LC---_1RF0LD_1LE1LC_0RF1RA_1RG1RF_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
