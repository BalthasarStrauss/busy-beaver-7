(* SBC7_20256.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20256) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20256_00 : ~halts (TM_from_str "1RB1RE_1RC0LE_1LD1LF_---0LA_0LC1RG_0LB0RE_1RC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0RE_1RD1RF_---0RA_0RC1LG_0RB0LE_1LC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20256_01 : ~halts (TM_from_str "1RB1RE_1RC0LE_1LD1RD_0RG1LA_---0LF_1RA1LD_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20256_02 : ~halts (TM_from_str "1RB1RE_1RC0LE_1LD1RE_0LF0LA_1RD0RG_0LB1LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20256_03 : ~halts (TM_from_str "1RB1RE_1RC0LF_0LD0RG_1RG0LE_0RC1LF_0LE0LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_20256_04 : ~halts (TM_from_str "1RB1RE_1RC0LF_0RD0RB_1LE0RA_0LB---_1LG0LD_0LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B C [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_20256_05 : ~halts (TM_from_str "1RB1RE_1RC0LF_0RD0RB_1LE0RA_0LB---_1LG0LD_0LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_20256_06 : ~halts (TM_from_str "1RB1RE_1RC0LF_0RD0RB_1LE0RA_0LB---_1LG0LF_0LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_20256_07 : ~halts (TM_from_str "1RB1RE_1RC0LF_0RD0RB_1LE0RA_0LB0RC_1LE0LG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_20256_08 : ~halts (TM_from_str "1RB1RE_1RC0LF_0RD0RB_1LE0RA_0LB0RG_1LE0LD_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_20256_09 : ~halts (TM_from_str "1RB1RE_1RC0LF_0RD0RB_1LE0RA_0LB0RG_1LE0LF_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_20256_10 : ~halts (TM_from_str "1RB1RE_1RC0LF_0RD0RB_1LE0RA_0LF---_1LG0LF_0LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_20256_11 : ~halts (TM_from_str "1RB1RE_1RC0LF_0RD0RG_1LE0RA_0LB---_1LE0LD_1LG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A G [1] [0] [0;0;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_20256_12 : ~halts (TM_from_str "1RB1RE_1RC0LF_0RD0RG_1LE0RA_0LB---_1LE0LF_1LG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A G [1] [0] [0;0;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20256_13 : ~halts (TM_from_str "1RB1RE_1RC0LF_0RD0RG_1LE0RA_0LB0LA_1LE0LD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D C [0] [0] [1;0;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20256_14 : ~halts (TM_from_str "1RB1RE_1RC0LF_0RD0RG_1LE0RA_0LB0LA_1LE0LF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D C [0] [0] [1;0;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.
