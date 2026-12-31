(* SBC7_18695.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18695) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18695_00 : ~halts (TM_from_str "1RB0LF_0RC0RG_0RD1LE_1LE1RF_0LA0RB_1RG0LC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C G [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011011 d1=011111 d1a=- *)
Lemma sbc7_18695_01 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LD0RA_1LE---_1LF0LD_1RB0LC_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LG_1RD0LA_1RE---_1RF0RD_1LB0RC_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D E [0] [1] [0;1;0] [1] [0;1;1;0;1;1] [0;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_18695_02 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LD0RF_1LE0RB_1RC0LA_0LA0RD_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D B [0] [0] [0;1;1] [0] [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_18695_03 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LD1RA_0LD1RE_0LA0RA_1LA1LD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18695_04 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LD1RA_0LE---_1RB0LF_0RC0LG_0RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18695_05 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LD1RA_0LE---_1RF0LF_0RC0LG_0RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18695_06 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LD1RA_0LE---_1RG0LF_0RC0LG_0RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18695_07 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LD1RA_0LE0LA_0LF0LF_1RC0LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18695_08 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LD1RA_0LE0LA_1RD0LF_1RC0LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18695_09 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LD1RA_0LE1RC_1RD0LF_1LE0LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_18695_10 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LD1RA_0LE1RC_1RF0LF_1RC0LB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_18695_11 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LD1RE_1LE0LC_0LA1RA_0RC0RB_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C B [0] [0] [1;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [1;1;0;1;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_18695_12 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LD1RE_1LE0LD_0LA1RA_0RC0RB_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C B [0] [0] [1;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [1;1;0;1;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=010011 d1=010111 d1a=- *)
Lemma sbc7_18695_13 : ~halts (TM_from_str "1RB0LF_0RC0RG_1RD1LA_1LE0RA_0LA0LE_1LE0RF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B C [0] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;1;0;1;1;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18695_14 : ~halts (TM_from_str "1RB0LF_0RC1LA_0LD0RD_0RE1LG_1LA1RF_1RD0LB_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
