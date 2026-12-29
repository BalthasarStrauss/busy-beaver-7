(* SBC7_1865.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1865) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_1865_00 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LD1LA_1RE1RF_1RA1RF_0RB0RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_1865_01 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LD1LA_1RE1RF_1RA1RF_0RB1RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_1865_02 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LD1LA_1RE1RG_0RF1LB_1LB---_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_1865_03 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LD1LA_1RE1RG_0RF1RG_1LB---_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_1865_04 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LD1LA_1RE1RG_1RF1LB_1LA---_0RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_1865_05 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LD1LA_1RE1RG_1RF1RG_1LA---_0RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_1865_06 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LF0RD_1RE---_1LA0RG_0RF0LE_1RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1865_07 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LG0LD_0LE0RF_1RF1LA_0RG---_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1LD_1RG0RD_0RE0LF_1LF1RA_0LG---_1RD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1865_08 : ~halts (TM_from_str "1RB0LC_0LC1RD_1RF1LA_0LE0LF_1LC1RE_1LD0RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1LD_1LF1RA_0RE0RF_1RC1LE_1RD0LG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1865_09 : ~halts (TM_from_str "1RB0LC_0LC1RE_---1LD_0LE0RG_1LF0LB_1LA1LD_1RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1LE_---1RD_0RE0LG_1RF0RB_1RA1RD_1LF1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_1865_10 : ~halts (TM_from_str "1RB0LC_0LC1RE_---1LD_0LE1LD_1RA1RF_0LB0RG_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_1865_11 : ~halts (TM_from_str "1RB0LC_0LC1RE_---1LD_0LE1LD_1RA1RF_1RA0RG_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1865_12 : ~halts (TM_from_str "1RB0LC_0LC1RE_0RE0LD_1RE1LA_1LF---_1RC0RG_0RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1865_13 : ~halts (TM_from_str "1RB0LC_0LC1RE_1LA0LD_1LB0RF_0LD---_1RG0LD_0RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1865_14 : ~halts (TM_from_str "1RB0LC_0LC1RE_1LA0LD_1LB0RF_0LD---_1RG1RB_0RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.
