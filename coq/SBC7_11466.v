(* SBC7_11466.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11466) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11466_00 : ~halts (TM_from_str "1RB1RD_1RC1LD_0RD---_0LE0RG_1LF0RC_1RF1LA_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11466_01 : ~halts (TM_from_str "1RB1RD_1RC1LD_0RD---_0LE0RG_1LF0RC_1RF1LA_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111000 d1=111001 d1a=- *)
Lemma sbc7_11466_02 : ~halts (TM_from_str "1RB1RD_1RC1LD_0RD0RC_0RE0LF_1LA1RG_0LB0LA_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_11466_03 : ~halts (TM_from_str "1RB1RD_1RC1LD_0RD0RF_0LE0RC_1LB---_0RA0LG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_11466_04 : ~halts (TM_from_str "1RB1RD_1RC1LD_0RD0RF_0LE0RC_1LB0LB_0RA0LG_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_11466_05 : ~halts (TM_from_str "1RB1RD_1RC1LD_0RD0RF_0LE0RC_1LB0LG_0RA1LF_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_11466_06 : ~halts (TM_from_str "1RB1RD_1RC1LD_0RD0RF_0LE0RC_1LB0LG_0RA1RD_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_11466_07 : ~halts (TM_from_str "1RB1RD_1RC1LD_0RD0RF_1LE0RC_1RF---_0RA0LG_0LB1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111000 d1=111001 d1a=- *)
Lemma sbc7_11466_08 : ~halts (TM_from_str "1RB1RD_1RC1LD_0RD0RG_0RE0LF_1LA1RA_0LB0LA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_11466_09 : ~halts (TM_from_str "1RB1RD_1RC1LD_0RD1RA_1LE0LF_0LB1LE_0RB0LG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1RD_0LD1LA_1RE0RF_0RB1RE_0LB0RG_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_11466_10 : ~halts (TM_from_str "1RB1RD_1RC1LD_0RD1RA_1LE0LF_0LB1LE_0RB1LG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1RD_0LD1LA_1RE0RF_0RB1RE_0LB1RG_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11466_11 : ~halts (TM_from_str "1RB1RD_1RC1LD_1LA---_1RG0LE_1RF1LA_0RA0RF_1RE1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11466_12 : ~halts (TM_from_str "1RB1RD_1RC1LD_1LA0RA_0LG0RE_1LF1RC_0LB---_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1RD_1RA0LA_0RG0LE_1RF1LC_0RB---_1RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11466_13 : ~halts (TM_from_str "1RB1RD_1RC1LD_1LA0RG_1LF0RE_0RC0LD_1RC1LA_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11466_14 : ~halts (TM_from_str "1RB1RD_1RC1LD_1LA1LD_0LG0RE_1LF1RC_0LB---_0RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1RD_1RA1RD_0RG0LE_1RF1LC_0RB---_0LE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
