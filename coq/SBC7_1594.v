(* SBC7_1594.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1594) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1594_00 : ~halts (TM_from_str "1RB0LB_1LC0LC_0LF1LD_0RE---_1LG0RC_1RD1LE_0LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0RC_0RF1RD_0LE---_1RG0LC_1LD1RE_0RF1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101000 d1=101001 d1a=- *)
Lemma sbc7_1594_01 : ~halts (TM_from_str "1RB0LB_1LC0LD_---1LD_0LE0RG_1LF0RE_1RG1LA_1RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A D B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;1;0;0;0] [1;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_1594_02 : ~halts (TM_from_str "1RB0LB_1LC0LD_0LE1LA_1LD1LC_1LF0RE_0RG---_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0RD_0RE1RA_1RD1RC_1RF0LE_0LG---_0LD1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G D A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_1594_03 : ~halts (TM_from_str "1RB0LB_1LC0LD_0RB1LD_1LA1RE_0RF---_1RG0LC_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0RD_0LB1RD_1RA1LE_0LF---_1LG0RC_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_1594_04 : ~halts (TM_from_str "1RB0LB_1LC0LD_0RB1LD_1LA1RE_0RF---_1RG0LD_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0RD_0LB1RD_1RA1LE_0LF---_1LG0RD_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_1594_05 : ~halts (TM_from_str "1RB0LB_1LC0LD_0RE1LD_1LA1RC_1RF0LD_0LF0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0RD_0LE1RD_1RA1LC_1LF0RD_0RF0LG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_1594_06 : ~halts (TM_from_str "1RB0LB_1LC0LD_0RF1LD_1LA1RE_0RF---_1RG0LD_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0RD_0LF1RD_1RA1LE_0LF---_1LG0RD_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_1594_07 : ~halts (TM_from_str "1RB0LB_1LC0LD_1LA0LC_0RE1RD_1LC1RF_0LF0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0RD_1RA0RC_0LE1LD_1RC1LF_0RF0LG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_1594_08 : ~halts (TM_from_str "1RB0LB_1LC0LD_1LA1LD_0RE1RF_1RG0LC_0RB---_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0RD_1RA1RD_0LE1LF_1LG0RC_0LB---_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1594_09 : ~halts (TM_from_str "1RB0LB_1LC0LD_1LD0RD_0LF0RE_0RC---_1RE1LG_1RG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0RD_1RD0LD_0RF0LE_0LC---_1LE1RG_1LG1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1594_10 : ~halts (TM_from_str "1RB0LB_1LC0LD_1LD0RD_0LF0RE_0RC---_1RG1LF_0RC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0RD_1RD0LD_0RF0LE_0LC---_1LG1RF_0LC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1594_11 : ~halts (TM_from_str "1RB0LB_1LC0LD_1LD0RD_0LF0RE_0RC1LA_1RE1LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0RD_1RD0LD_0RF0LE_0LC1RA_1LE1RG_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_1594_12 : ~halts (TM_from_str "1RB0LB_1LC0LD_1LE1LA_1LD1LC_1LF0RG_0RE---_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0RD_1RE1RA_1RD1RC_1RF0LG_0LE---_0LD1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G D A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1594_13 : ~halts (TM_from_str "1RB0LB_1LC0LD_1LG0RD_0LF1LE_0RC---_1RE1LC_0LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0RD_1RG0LD_0RF1RE_0LC---_1LE1RC_0RF1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1594_14 : ~halts (TM_from_str "1RB0LB_1LC0LD_1LG1RA_0LE1LF_1RF1LB_0RG---_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0RD_1RG1LA_0RE1RF_1LF1RB_0LG---_1RD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
