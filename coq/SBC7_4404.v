(* SBC7_4404.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4404) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4404_00 : ~halts (TM_from_str "1RB0LG_1LC---_1LD0LB_1RE1LD_0RA1RF_0LG0RE_1LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4404_01 : ~halts (TM_from_str "1RB0LG_1LC---_1LD0RD_0LF0RE_0RC1LA_1RE1LF_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC---_1RD0LD_0RF0LE_0LC1RA_1LE1RF_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4404_02 : ~halts (TM_from_str "1RB0LG_1LC---_1LD0RD_0LF1RE_0RC0LA_1RE1LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC---_1RD0LD_0RF1LE_0LC0RA_1LE1RC_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4404_03 : ~halts (TM_from_str "1RB0LG_1LC---_1LE0RD_0LF0RE_0LF1RA_1RG1LC_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC---_1RE0LD_0RF0LE_0RF1LA_1LG1RC_0LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_4404_04 : ~halts (TM_from_str "1RB0LG_1LC---_1LE1LD_1LC0RF_1RD0LG_1RD1RA_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC---_1RE1RD_1RC0LF_1LD0RG_1LD1LA_0RD1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_4404_05 : ~halts (TM_from_str "1RB0LG_1LC---_1LF1RD_0RC0RE_1LD0RA_0LA0LF_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC---_1RF1LD_0LC0LE_1RD0LA_0RA0RF_1RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_4404_06 : ~halts (TM_from_str "1RB0LG_1LC---_1LF1RD_0RC0RE_1LD0RA_0LA0LF_1LF1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC---_1RF1LD_0LC0LE_1RD0LA_0RA0RF_1RF1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_4404_07 : ~halts (TM_from_str "1RB0LG_1LC---_1LF1RD_0RC0RE_1RD0RA_0LA0LF_1LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC---_1RF1LD_0LC0LE_1LD0LA_0RA0RF_1RF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_4404_08 : ~halts (TM_from_str "1RB0LG_1LC---_1LF1RD_0RC0RE_1RD0RA_0LA0LF_1LF1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC---_1RF1LD_0LC0LE_1LD0LA_0RA0RF_1RF1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_4404_09 : ~halts (TM_from_str "1RB0LG_1LC---_1LF1RD_1RE1LD_0RC0RC_0LA0LA_1LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC---_1RF1LD_1LE1RD_0LC0LC_0RA0RA_1RA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E A F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_4404_10 : ~halts (TM_from_str "1RB0LG_1LC---_1LG0LD_1RE0LA_0RF0RE_1RC1RD_1RB1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_4404_11 : ~halts (TM_from_str "1RB0LG_1LC---_1LG1LD_1RE0LF_1RC0RF_1RG0RD_0LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC---_1RG1RD_1LE0RF_1LC0LF_1LG0LD_0RA1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E A D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4404_12 : ~halts (TM_from_str "1RB0LG_1LC---_1LG1LD_1RE0LF_1RC1RD_0LA0RD_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC---_1RG1RD_1LE0RF_1LC1LD_0RA0LD_0LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4404_13 : ~halts (TM_from_str "1RB0LG_1LC---_1LG1LD_1RE0LF_1RC1RD_0LA0RD_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC---_1RG1RD_1LE0RF_1LC1LD_0RA0LD_1LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4404_14 : ~halts (TM_from_str "1RB0LG_1LC---_1RA0RD_0RF0LE_1LF0LB_1LG0RG_1LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC---_1LA0LD_0LF0RE_1RF0RB_1RG0LG_1RC1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
