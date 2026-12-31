(* SBC7_11236.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11236) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11236_00 : ~halts (TM_from_str "1RB1RD_0LC1LF_1RB0RD_1LE0RA_1RE1LB_0LE1LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC1RF_1LB0LD_1RE0LA_1LE1RB_0RE1RG_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_11236_01 : ~halts (TM_from_str "1RB1RD_0LC1LG_0LD1LB_1RE0LG_0RF---_0RA0RE_0RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_11236_02 : ~halts (TM_from_str "1RB1RD_0LC1LG_0LD1LB_1RE0LG_0RF---_0RA0RE_0RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11236_03 : ~halts (TM_from_str "1RB1RD_0LC1LG_1LE0RD_1RC1RF_1LF1LC_0LA0LB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC1RG_1RE0LD_1LC1LF_1RF1RC_0RA0RB_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_11236_04 : ~halts (TM_from_str "1RB1RD_0LC1LG_1RF0LD_1LE0RC_1LC0LB_0RA0RD_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC1RG_1LF0RD_1RE0LC_1RC0RB_0LA0LD_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11236_05 : ~halts (TM_from_str "1RB1RD_0LC1RA_0RD1LB_0LE0RF_1RF0LC_0RG---_1LB1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11236_06 : ~halts (TM_from_str "1RB1RD_0LC1RA_0RD1LB_0LE0RF_1RF0LC_0RG---_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=11111 *)
Lemma sbc7_11236_07 : ~halts (TM_from_str "1RB1RD_0LC1RB_0LE0LD_1RE0LE_1RF0RG_1RA0RE_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_11236_08 : ~halts (TM_from_str "1RB1RD_0LC1RC_0LG1RD_1RE0RG_1LF0RA_1LA1LD_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11236_09 : ~halts (TM_from_str "1RB1RD_0LC1RC_0RF0RD_1LE0LB_1LB---_1LG0RG_1RG0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001111 d1=101111 d1a=1 *)
Lemma sbc7_11236_10 : ~halts (TM_from_str "1RB1RD_0LC1RC_1RA0LD_0RE0RF_1LF0RA_1LG---_0LC1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1;1;1] [1;0;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_11236_11 : ~halts (TM_from_str "1RB1RD_0LC1RC_1RA0LD_0RE0RF_1LF0RA_1LG---_0LC1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11236_12 : ~halts (TM_from_str "1RB1RD_0LC1RC_1RA1LC_0RE0RG_0LF0RC_1LA0LD_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11236_13 : ~halts (TM_from_str "1RB1RD_0LC1RC_1RF0RD_1LE0LB_1LB---_0RA0LG_0RF0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_11236_14 : ~halts (TM_from_str "1RB1RD_0LC1RD_0LE0LD_1RE0LE_1RF0RG_1RA0RE_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1] [0;1;1] 15000%N. Qed.
