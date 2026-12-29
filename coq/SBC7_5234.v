(* SBC7_5234.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5234) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5234_00 : ~halts (TM_from_str "1RB0RC_1LA1RF_0RB1LD_0LE---_1LA0LE_0LG1RC_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5234_01 : ~halts (TM_from_str "1RB0RC_1LA1RF_0RB1LD_0LE0RG_1LA0LE_0LD1RC_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5234_02 : ~halts (TM_from_str "1RB0RC_1LA1RF_0RB1LD_0LE0RG_1LA0RF_0LD1RC_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_5234_03 : ~halts (TM_from_str "1RB0RC_1LA1RF_0RB1LD_0LE1RE_1LC0LG_1RA1RD_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_5234_04 : ~halts (TM_from_str "1RB0RC_1LA1RF_1LD0RC_0LE0RD_0RA1LG_1RD0RC_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_5234_05 : ~halts (TM_from_str "1RB0RC_1LA1RF_1LE1LD_0RA1LG_0LD0RE_1RE0RC_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=11111 *)
Lemma sbc7_5234_06 : ~halts (TM_from_str "1RB0RC_1LA1RF_1RA1RD_1LD0LE_0LC0LF_1RC0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000111 d1=100111 d1a=1 *)
Lemma sbc7_5234_07 : ~halts (TM_from_str "1RB0RC_1LA1RF_1RB0LD_1LE0LA_1LC0RG_0RA0RE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;1] [1;0;0;1;1;1] [1;1;0;1;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=110 d1=010 d1a=- *)
Lemma sbc7_5234_08 : ~halts (TM_from_str "1RB0RC_1LA1RF_1RB0LD_1LE0LG_1LB1LD_1RC0LA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1LF_1LB0RD_1RE0RG_1RB1RD_1LC0RA_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=110 d1=010 d1a=- *)
Lemma sbc7_5234_09 : ~halts (TM_from_str "1RB0RC_1LA1RF_1RB0LD_1LE0LG_1LB1LD_1RC0LA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1LF_1LB0RD_1RE0RG_1RB1RD_1LC0RA_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=110 d1=010 d1a=- *)
Lemma sbc7_5234_10 : ~halts (TM_from_str "1RB0RC_1LA1RF_1RB0LD_1LE1LG_1LB1LD_1RC0LA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1LF_1LB0RD_1RE1RG_1RB1RD_1LC0RA_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=110 d1=010 d1a=- *)
Lemma sbc7_5234_11 : ~halts (TM_from_str "1RB0RC_1LA1RF_1RB0LD_1LE1LG_1LB1LD_1RC0LA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1LF_1LB0RD_1RE1RG_1RB1RD_1LC0RA_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=110 d1=010 d1a=- *)
Lemma sbc7_5234_12 : ~halts (TM_from_str "1RB0RC_1LA1RF_1RB0LD_1LE1LG_1LB1LD_1RC0LG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1LF_1LB0RD_1RE1RG_1RB1RD_1LC0RG_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5234_13 : ~halts (TM_from_str "1RB0RC_1LA1RG_0RF1LD_0LE0RB_1RC0LC_0LA1RE_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1111 *)
Lemma sbc7_5234_14 : ~halts (TM_from_str "1RB0RC_1LA1RG_1RA1RD_1LD0LE_0LC0LF_0LB0LC_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1] [1;1;1] 15000%N. Qed.
