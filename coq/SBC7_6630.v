(* SBC7_6630.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6630) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6630_00 : ~halts (TM_from_str "1RB0RG_0RC1LE_0LD1RF_1LE---_0LA1LB_0RG0RD_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6630_01 : ~halts (TM_from_str "1RB0RG_0RC1LE_0LD1RF_1LE---_0LA1RF_0RG0RD_0LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6630_02 : ~halts (TM_from_str "1RB0RG_0RC1LE_0LD1RF_1LE---_0LA1RF_0RG0RD_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_6630_03 : ~halts (TM_from_str "1RB0RG_0RC1LE_0RD0RB_1LA1RA_---0LF_0LA0LA_0LD0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_6630_04 : ~halts (TM_from_str "1RB0RG_0RC1LE_0RD0RB_1LA1RA_---0LF_0LA1LA_0LD0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_6630_05 : ~halts (TM_from_str "1RB0RG_0RC1LE_0RD0RB_1LE1RA_0LF1RF_0LA0LB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_6630_06 : ~halts (TM_from_str "1RB0RG_0RC1LE_0RD0RB_1LE1RA_0LF1RF_0LA0LB_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_6630_07 : ~halts (TM_from_str "1RB0RG_0RC1LE_0RD0RF_1LA1RA_---0LF_0LA0RB_0LD0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_6630_08 : ~halts (TM_from_str "1RB0RG_0RC1LE_1LD0RA_0RB---_1LF0LG_1RB0LB_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1RE_1RD0LA_0LB---_1RF0RG_1LB0RB_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_6630_09 : ~halts (TM_from_str "1RB0RG_0RC1LE_1LD0RA_0RB---_1LF0LG_1RB1LD_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1RE_1RD0LA_0LB---_1RF0RG_1LB1RD_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_6630_10 : ~halts (TM_from_str "1RB0RG_0RC1LE_1LD0RA_0RB---_1LF0LG_1RB1LE_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1RE_1RD0LA_0LB---_1RF0RG_1LB1RE_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_6630_11 : ~halts (TM_from_str "1RB0RG_0RC1LE_1LD0RA_0RB---_1LF0LG_1RF1LE_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1RE_1RD0LA_0LB---_1RF0RG_1LF1RE_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6630_12 : ~halts (TM_from_str "1RB0RG_0RC1LE_1LD1RA_0LE0RA_1RB0RF_0LC0RB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6630_13 : ~halts (TM_from_str "1RB0RG_0RC1LE_1LD1RA_0LE1LB_1RF1LD_0RC---_0LD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6630_14 : ~halts (TM_from_str "1RB0RG_0RC1LE_1LD1RA_0LE1LF_1RF1LD_0RC---_0LD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
