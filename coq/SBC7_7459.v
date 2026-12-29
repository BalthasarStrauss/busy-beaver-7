(* SBC7_7459.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7459) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7459_00 : ~halts (TM_from_str "1RB1LC_0LC1RF_1RD1LC_---0LE_0RF1LA_1RG0RD_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110010 d1=110110 d1a=1101 *)
Lemma sbc7_7459_01 : ~halts (TM_from_str "1RB1LC_0LC1RF_1RE1LD_0LB0LG_1LF0RA_0RE0RA_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110010 d1=110110 d1a=1101 *)
Lemma sbc7_7459_02 : ~halts (TM_from_str "1RB1LC_0LC1RF_1RE1LD_0LB0LG_1LF0RA_0RE0RA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_7459_03 : ~halts (TM_from_str "1RB1LC_0LC1RG_0LA0RD_1LE0RB_1LF---_1RB0LD_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1LG_0RA0LD_1RE0LB_1RF---_1LB0RD_1RA1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G F A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_7459_04 : ~halts (TM_from_str "1RB1LC_0LC1RG_0LA0RD_1LE0RB_1LF---_1RG0LD_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1LG_0RA0LD_1RE0LB_1RF---_1LG0RD_1RA1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G F A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7459_05 : ~halts (TM_from_str "1RB1LC_0LC1RG_0LD1LB_1RD1RE_0RF0LC_1RA0RD_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_7459_06 : ~halts (TM_from_str "1RB1LC_0LC1RG_0RF0LD_0LE---_1RC1LB_1LD0RB_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1LG_0LF0RD_0RE---_1LC1RB_1RD0LB_0LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_7459_07 : ~halts (TM_from_str "1RB1LC_0LC1RG_0RG0RD_1LE0LC_0LF0RB_1LA---_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_7459_08 : ~halts (TM_from_str "1RB1LC_0LC1RG_1LE0RD_0RB0LA_1LF---_1LD0LD_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1LG_1RE0LD_0LB0RA_1RF---_1RD0RD_1RA1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G F A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_7459_09 : ~halts (TM_from_str "1RB1LC_0LC1RG_1LE0RD_0RB0LA_1LF---_1RB0LD_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1LG_1RE0LD_0LB0RA_1RF---_1LB0RD_1RA1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G F A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7459_10 : ~halts (TM_from_str "1RB1LC_0LC1RG_1LE1RD_0RC0LF_0LA0RB_0LE0RA_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1LG_1RE1LD_0LC0RF_0RA0LB_0RE0LA_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=111011 d1=111111 d1a=11 *)
Lemma sbc7_7459_11 : ~halts (TM_from_str "1RB1LC_0RC---_0LD0LA_1RE1RF_1LF0RB_1LG1RD_1LC1RG") c0.
Proof. solve_sbc7_vm 5000%N 7%nat C F E (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=111011 d1=111111 d1a=11 *)
Lemma sbc7_7459_12 : ~halts (TM_from_str "1RB1LC_0RC---_0LD0LA_1RE1RF_1RF0RB_1LG1RD_1LC1RG") c0.
Proof. solve_sbc7_vm 5000%N 7%nat C F E (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=111011 d1=111111 d1a=11 *)
Lemma sbc7_7459_13 : ~halts (TM_from_str "1RB1LC_0RC---_0LD0LA_1RE1RF_1RF0RB_1RG1RD_1LC0LD") c0.
Proof. solve_sbc7_vm 5000%N 7%nat C F E (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=111011 d1=111111 d1a=11 *)
Lemma sbc7_7459_14 : ~halts (TM_from_str "1RB1LC_0RC---_0LD0LA_1RE1RF_1RF0RB_1RG1RD_1LC1RG") c0.
Proof. solve_sbc7_vm 5000%N 7%nat C F E (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1] 15000%N. Qed.
