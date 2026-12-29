(* SBC7_7734.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7734) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7734_00 : ~halts (TM_from_str "1RB1LC_1LA1LA_0RC0LD_0LE---_1LF0RF_0RG0LB_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RA_0LC0RD_0RE---_1RF0LF_0LG0RB_1LE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_7734_01 : ~halts (TM_from_str "1RB1LC_1LA1LC_0LD0LE_0RE0LB_1RF---_0RG1LC_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RC_0RD0RE_0LE0RB_1LF---_0LG1RC_0RB1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_7734_02 : ~halts (TM_from_str "1RB1LC_1LA1LC_0LD0LE_0RE0LF_1RF---_0RG1LC_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RC_0RD0RE_0LE0RF_1LF---_0LG1RC_0RB1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_7734_03 : ~halts (TM_from_str "1RB1LC_1LA1LC_0LD0LF_0RE1LB_1RB1RG_1RD---_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RC_0RD0RF_0LE1RB_1LB1LG_1LD---_1RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_7734_04 : ~halts (TM_from_str "1RB1LC_1LA1LC_0LD1LE_0RA1LB_1RF---_1LD0RG_0LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RC_0RD1RE_0LA1RB_1LF---_1RD0LG_0RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_7734_05 : ~halts (TM_from_str "1RB1LC_1LA1LC_0LD1LE_0RA1LB_1RF---_1LD0RG_1RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RC_0RD1RE_0LA1RB_1LF---_1RD0LG_1LB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_7734_06 : ~halts (TM_from_str "1RB1LC_1LA1LC_0LD1LE_1LB1LB_1RF---_1LD0RG_1RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RC_0RD1RE_1RB1RB_1LF---_1RD0LG_1LB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_7734_07 : ~halts (TM_from_str "1RB1LC_1LA1LC_0LD1LE_1LE1LB_1RF---_1LD0RG_1RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RC_0RD1RE_1RE1RB_1LF---_1RD0LG_1LB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_7734_08 : ~halts (TM_from_str "1RB1LC_1LA1LC_0LD1LE_1RC1LB_1RF---_1LD0RG_1RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RC_0RD1RE_1LC1RB_1LF---_1RD0LG_1LB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_7734_09 : ~halts (TM_from_str "1RB1LC_1LA1LC_0LD1LF_0RE1LB_1RB1RG_1RG---_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RC_0RD1RF_0LE1RB_1LB1LG_1LG---_1RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_7734_10 : ~halts (TM_from_str "1RB1LC_1LA1LC_0LD1LG_0RE1LB_1LD0RF_1RB1RE_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RC_0RD1RG_0LE1RB_1RD0LF_1LB1LE_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_7734_11 : ~halts (TM_from_str "1RB1LC_1LA1LC_1LD1RE_1LE1LF_0RD0RG_0LB---_0RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RC_1RD1LE_1RE1RF_0LD0LG_0RB---_0LC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_7734_12 : ~halts (TM_from_str "1RB1LC_1LA1LC_1LD1RE_1LE1LG_0LB0RF_0RC1RB_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RC_1RD1LE_1RE1RG_0RB0LF_0LC1LB_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_7734_13 : ~halts (TM_from_str "1RB1LC_1LA1LC_1RD0LG_1RE1LE_0RB1RF_---0RD_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RC_1LD0RG_1LE1RE_0LB1LF_---0LD_0RC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E G C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7734_14 : ~halts (TM_from_str "1RB1LC_1LA1LC_1RD1LE_---0LE_1RF1LA_1RG0RD_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.
