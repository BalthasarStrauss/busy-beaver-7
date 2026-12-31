(* SBC7_16588.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16588) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_16588_00 : ~halts (TM_from_str "1RB1RA_0RC0RE_1LB1RD_1LB---_1LG0LF_1LE0RA_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E A [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_16588_01 : ~halts (TM_from_str "1RB1RA_0RC0RE_1LD1LD_0LA0LF_1LF1RB_1LG1LC_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0LE_1RD1RD_0RA0RF_1RF1LB_1RG1RC_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G D [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_16588_02 : ~halts (TM_from_str "1RB1RA_0RC0RE_1RD1LE_0LC---_1LF0LG_0RA0LG_1LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E A [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_16588_03 : ~halts (TM_from_str "1RB1RA_0RC0RE_1RD1LE_1LB---_1LG0LF_1LE0RA_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E A [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_16588_04 : ~halts (TM_from_str "1RB1RA_0RC0RE_1RD1LE_1LB---_1LG0LF_1LE0RA_0RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E A [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_16588_05 : ~halts (TM_from_str "1RB1RA_0RC0RE_1RD1LF_1LB---_1LG0LF_1LE0RA_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E A [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_16588_06 : ~halts (TM_from_str "1RB1RA_0RC0RE_1RD1RD_1LB---_1LG0LF_1LE0RA_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E A [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_16588_07 : ~halts (TM_from_str "1RB1RA_0RC0RF_0RD1LE_0LE---_1LF0RA_1LG0LE_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F A [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_16588_08 : ~halts (TM_from_str "1RB1RA_0RC0RF_0RD1LF_0LE---_1LF0RA_1LG0LE_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F A [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_16588_09 : ~halts (TM_from_str "1RB1RA_0RC0RF_0RD1LF_0LE---_1LF0RA_1LG0LE_0RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F A [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_16588_10 : ~halts (TM_from_str "1RB1RA_0RC0RF_1LB0RD_0LE---_1LF0RA_1LG0LE_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F A [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_16588_11 : ~halts (TM_from_str "1RB1RA_0RC0RF_1LD0LC_0RC1LE_1LF0RC_1RA1LG_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_16588_12 : ~halts (TM_from_str "1RB1RA_0RC0RF_1LD0LC_1RD1LE_1LF0RC_1RA1LG_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=101110 d1=101010 d1a=- *)
Lemma sbc7_16588_13 : ~halts (TM_from_str "1RB1RA_0RC0RF_1LD0LG_1LE0LC_0RA0RD_1RE---_1LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D A [1] [0] [0;1;0;1] [0] [1;0;1;1;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_16588_14 : ~halts (TM_from_str "1RB1RA_0RC0RF_1LD1RF_0LE1RA_1RC1LC_0LA0LG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F F [1] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.
