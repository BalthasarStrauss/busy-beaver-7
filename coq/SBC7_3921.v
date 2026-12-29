(* SBC7_3921.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3921) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3921_00 : ~halts (TM_from_str "1RB0LF_0RC1LD_1LA0RE_1RC0RB_1RD1RG_1LA0LF_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3921_01 : ~halts (TM_from_str "1RB0LF_0RC1LD_1LA0RE_1RC0RB_1RD1RG_1LA0LF_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_3921_02 : ~halts (TM_from_str "1RB0LF_0RC1LD_1LA1RA_---1LE_0LF0RA_0LG0LB_1RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RD_1RA1LA_---1RE_0RF0LA_0RG0RB_1LA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat A F G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;1;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_3921_03 : ~halts (TM_from_str "1RB0LF_0RC1LD_1LA1RA_---1LE_0LG0RA_0LG0LB_1RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RD_1RA1LA_---1RE_0RG0LA_0RG0RB_1LA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat A F G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;1;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_3921_04 : ~halts (TM_from_str "1RB0LF_0RC1LD_1LA1RA_---1LE_0RG0RA_0LG0LB_1RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RD_1RA1LA_---1RE_0LG0LA_0RG0RB_1LA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat A F G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;1;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_3921_05 : ~halts (TM_from_str "1RB0LF_0RC1LD_1LD0LB_1LE1RG_1RA0LC_1RD1RE_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;1;1;1] [1;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3921_06 : ~halts (TM_from_str "1RB0LF_0RC1LD_1LD1RA_0LE0LG_1RF0LB_0RA0LB_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3921_07 : ~halts (TM_from_str "1RB0LF_0RC1LD_1LD1RA_0LE0LG_1RF0LB_0RA1RD_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=101000 d1=101010 d1a=10101 *)
Lemma sbc7_3921_08 : ~halts (TM_from_str "1RB0LF_0RC1LD_1LD1RA_0LE0RF_1RB0LB_0RC1RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E G F (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;1;0;0;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_3921_09 : ~halts (TM_from_str "1RB0LF_0RC1LD_1LD1RA_0LE0RF_1RF0LB_0RC1RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E F A (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3921_10 : ~halts (TM_from_str "1RB0LF_0RC1LD_1LD1RA_0LE0RG_1RF0LF_0RC1RD_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3921_11 : ~halts (TM_from_str "1RB0LF_0RC1LD_1LD1RE_0LE---_1RF0LB_0RA1LG_0LG0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3921_12 : ~halts (TM_from_str "1RB0LF_0RC1LD_1LD1RE_0LE0LG_1RF0LB_0RA0LD_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3921_13 : ~halts (TM_from_str "1RB0LF_0RC1LD_1LD1RE_0LE0LG_1RF0LB_0RA1LD_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3921_14 : ~halts (TM_from_str "1RB0LF_0RC1LD_1LD1RE_0LE0RA_0RG1RF_0LB---_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
