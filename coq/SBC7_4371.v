(* SBC7_4371.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4371) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4371_00 : ~halts (TM_from_str "1RB0LG_0RC0RF_1LD0RC_1LE0LG_0LD0LF_1RB---_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LF_1RD0LC_1RE0RG_0RD0RF_1LB---_1RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4371_01 : ~halts (TM_from_str "1RB0LG_0RC0RF_1LD0RD_0LE1RF_1RB1LC_1LB0LA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LF_1RD0LD_0RE1LF_1LB1RC_1RB0RA_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101000 d1=101100 d1a=1011 *)
Lemma sbc7_4371_02 : ~halts (TM_from_str "1RB0LG_0RC0RF_1LD0RG_0LE---_1RA1LF_0LB1RB_1RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1;0;1;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_4371_03 : ~halts (TM_from_str "1RB0LG_0RC0RF_1LD1LE_1LE---_1LA1LB_0RD1RB_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LF_1RD1RE_1RE---_1RA1RB_0LD1LB_0RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=- *)
Lemma sbc7_4371_04 : ~halts (TM_from_str "1RB0LG_0RC0RF_1LD1RA_0LE---_1LF1LA_0RC1RF_0RE1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_4371_05 : ~halts (TM_from_str "1RB0LG_0RC0RF_1LD1RA_0LE1LF_1RF1LD_0RC1RG_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4371_06 : ~halts (TM_from_str "1RB0LG_0RC0RF_1LD1RB_0LE---_1LA1LF_0LA1LD_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LF_1RD1LB_0RE---_1RA1RF_0RA1RD_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_4371_07 : ~halts (TM_from_str "1RB0LG_0RC0RF_1LD1RB_0LE0LD_1LA1LC_0LE1LB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LF_1RD1LB_0RE0RD_1RA1RC_0RE1RB_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_4371_08 : ~halts (TM_from_str "1RB0LG_0RC0RF_1LD1RB_0LE0LD_1LA1LC_0LE1RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LF_1RD1LB_0RE0RD_1RA1RC_0RE1LB_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_4371_09 : ~halts (TM_from_str "1RB0LG_0RC0RF_1LD1RB_0LE0LF_1LA1LC_0LE1RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LF_1RD1LB_0RE0RF_1RA1RC_0RE1LB_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4371_10 : ~halts (TM_from_str "1RB0LG_0RC0RF_1LD1RE_1LE0RF_1LA0LE_1RD0RF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LF_1RD1LE_1RE0LF_1RA0RE_1LD0LF_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101101 d1=101111 d1a=1 *)
Lemma sbc7_4371_11 : ~halts (TM_from_str "1RB0LG_0RC0RF_1LD1RF_1LE---_1LA0LD_0LG0RC_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LF_1RD1LF_1RE---_1RA0RD_0RG0LC_1RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;1] [1;0;1;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_4371_12 : ~halts (TM_from_str "1RB0LG_0RC0RF_1RD0LC_0LE---_1LG1LB_1RA1LD_1RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_4371_13 : ~halts (TM_from_str "1RB0LG_0RC0RF_1RD0LC_0LE1RG_1LF1LB_1RA1LD_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_4371_14 : ~halts (TM_from_str "1RB0LG_0RC0RF_1RD0LE_1RE0RA_1LC1LB_1RA1LC_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
