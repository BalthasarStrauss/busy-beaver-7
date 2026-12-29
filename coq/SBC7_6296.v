(* SBC7_6296.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6296) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=010101 d1a=- *)
Lemma sbc7_6296_00 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LD1LB_1LA1LG_1RF1LC_1LE0RA_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1;0;0] [0;1;0;1;0;1] [1;1;1;0;1;0] (@nil Sym) [1;0;1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111000 d1=111110 d1a=11111 *)
Lemma sbc7_6296_01 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LD1LB_1LE0LG_1RB1RA_1LG0LD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LE_0RD1RB_1RE0RG_1LB1LA_1RG0RD_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1;1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_6296_02 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LD1LB_1LE0LG_1RB1RA_1LG1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LE_0RD1RB_1RE0RG_1LB1LA_1RG1RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6296_03 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LD1LD_1LA0LG_1RA1RF_0RB0LF_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6296_04 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LD1LD_1LA0LG_1RA1RF_0RB0LF_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101101 d1=101111 d1a=1 *)
Lemma sbc7_6296_05 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LE0LD_0LB0LE_1RF0LG_1RA---_0RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;1] [1;0;1;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_6296_06 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LE0LD_1LA0LD_1LD1RG_---1LC_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LE_0RE0RD_1RA0RD_1RD1LG_---1RC_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1110 d1a=1 *)
Lemma sbc7_6296_07 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LE0LD_1LA1LG_1RA0RC_0RB---_0RG0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_6296_08 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LE0LD_1LA1RF_1LD1RG_---1LC_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LE_0RE0RD_1RA1LF_1RD1LG_---1RC_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_6296_09 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LE0LD_1RE1LC_1RA1LG_0LE---_1RC1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_6296_10 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LE0RD_1LA0LD_1LD1RG_---1LC_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LE_0RE0LD_1RA0RD_1RD1LG_---1RC_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_6296_11 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LF0LD_1RE1LF_1RA1RG_0LE0LD_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6296_12 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LG0LD_0RA0RD_0LF---_1LG0LB_1RD1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6296_13 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LG0LD_0RE0LB_1LD1RA_0RB0LF_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6296_14 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LG0LD_0RE0LB_1LD1RA_0RB1LC_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.
