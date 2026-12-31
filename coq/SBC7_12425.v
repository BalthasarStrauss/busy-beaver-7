(* SBC7_12425.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12425) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=010101 d1a=- *)
Lemma sbc7_12425_00 : ~halts (TM_from_str "1RB1RG_1LC1RD_1LC0RD_1RG1LE_0LF0RF_0LD0LC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [0;1;0;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12425_01 : ~halts (TM_from_str "1RB1RG_1LC1RD_1LD0LD_0LE0RF_1RF1LD_0RA0LC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12425_02 : ~halts (TM_from_str "1RB1RG_1LC1RD_1LD0LD_0LE0RF_1RF1RC_0RA0LC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_12425_03 : ~halts (TM_from_str "1RB1RG_1LC1RD_1LF0RD_0RA0LE_0LC0RF_1RG1LB_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LD_1RF0LD_0LA0RE_0RC0LF_1LG1RB_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_12425_04 : ~halts (TM_from_str "1RB1RG_1LC1RD_1RA0RD_0LE1LA_1RC0LF_1LC1LE_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12425_05 : ~halts (TM_from_str "1RB1RG_1LC1RD_1RB1LC_1RE0RB_1RF0LA_1LE0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12425_06 : ~halts (TM_from_str "1RB1RG_1LC1RD_1RB1LC_1RE0RB_1RF0LA_1RG1LE_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12425_07 : ~halts (TM_from_str "1RB1RG_1LC1RD_1RD0LB_0RE0RA_0RF1LG_1RA0RA_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat B A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12425_08 : ~halts (TM_from_str "1RB1RG_1LC1RD_1RD0LD_0LE0RF_1RF1LD_0RA0LC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_12425_09 : ~halts (TM_from_str "1RB1RG_1LC1RD_1RF1LA_0RA1LE_---0LF_1RA1LB_1RE1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12425_10 : ~halts (TM_from_str "1RB1RG_1LC1RE_0LC0LD_1LA1LC_1RF0LD_0RB0RA_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_12425_11 : ~halts (TM_from_str "1RB1RG_1LC1RE_0LD0LC_1LA1LF_0RA0RF_0LE0LB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LE_0RD0RC_1RA1RF_0LA0LF_0RE0RB_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_12425_12 : ~halts (TM_from_str "1RB1RG_1LC1RE_0LD0LC_1LE1LC_1RF0RA_0LE0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_12425_13 : ~halts (TM_from_str "1RB1RG_1LC1RE_0LE0LD_1LA0RE_1RF0LG_0RB0RA_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12425_14 : ~halts (TM_from_str "1RB1RG_1LC1RE_0LE0LD_1LA1LC_1RF0LD_0RB0RA_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
