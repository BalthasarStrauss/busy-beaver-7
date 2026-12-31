(* SBC7_10491.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10491) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_10491_00 : ~halts (TM_from_str "1RB1RA_0RC1RD_1LA0RG_1RE0LC_1LF0RA_1LD0LC_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_10491_01 : ~halts (TM_from_str "1RB1RA_0RC1RD_1LA1LF_1RE0RG_1LF0RA_0LD0LC_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_10491_02 : ~halts (TM_from_str "1RB1RA_0RC1RD_1LA1LF_1RE1RG_1LF0RA_0LD0LC_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_10491_03 : ~halts (TM_from_str "1RB1RA_0RC1RD_1LA1LG_1RE1RF_0LD0RA_1LG---_0LD0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_10491_04 : ~halts (TM_from_str "1RB1RA_0RC1RD_1LD0RE_0LE---_1RG0LF_0LB0RA_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_10491_05 : ~halts (TM_from_str "1RB1RA_0RC1RD_1LD0RE_0LE---_1RG0LF_0LB0RA_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_10491_06 : ~halts (TM_from_str "1RB1RA_0RC1RD_1LD1RB_0LE1LC_---1LF_1LG0LG_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1LD_1RD1LB_0RE1RC_---1RF_1RG0RG_0RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_10491_07 : ~halts (TM_from_str "1RB1RA_0RC1RD_1LD1RB_0LE1LF_---1LF_1LG0LG_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1LD_1RD1LB_0RE1RF_---1RF_1RG0RG_0RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_10491_08 : ~halts (TM_from_str "1RB1RA_0RC1RD_1LD1RB_0LE1RD_---1LF_1LG0LG_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1LD_1RD1LB_0RE1LD_---1RF_1RG0RG_0RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10491_09 : ~halts (TM_from_str "1RB1RA_0RC1RD_1LD1RF_0LE---_1RB0LB_0RG0LA_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10491_10 : ~halts (TM_from_str "1RB1RA_0RC1RD_1LD1RF_0LE---_1RB0LB_0RG0LA_0LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10491_11 : ~halts (TM_from_str "1RB1RA_0RC1RD_1LD1RF_0LE0RG_1RB0LB_0RD0LA_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10491_12 : ~halts (TM_from_str "1RB1RA_0RC1RD_1LD1RG_0LE0RF_1RF0LB_0RC---_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101110 d1=101010 d1a=- *)
Lemma sbc7_10491_13 : ~halts (TM_from_str "1RB1RA_0RC1RF_1RD1RE_1LE0LG_0RA0LD_0RC---_1RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;1;1;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10491_14 : ~halts (TM_from_str "1RB1RA_0RC1RG_0LD0RE_1RE0LE_0RF0LE_1LC1RB_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
