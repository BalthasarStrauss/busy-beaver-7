(* SBC7_11371.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11371) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=110011 d1=111011 d1a=1111 *)
Lemma sbc7_11371_00 : ~halts (TM_from_str "1RB1RD_1LC1LF_1RA1RA_1LE0RC_1LB1LE_---0LG_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RF_1LA1LA_1RE0LC_1RB1RE_---0RG_0RE0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;1;0;1;1] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11371_01 : ~halts (TM_from_str "1RB1RD_1LC1LG_---0LD_0LE1LB_1RF0LA_0RG1RE_1RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1001 d1=1000 d1a=- *)
Lemma sbc7_11371_02 : ~halts (TM_from_str "1RB1RD_1LC1LG_0LD0LC_0RE1LB_1RF---_0RA0LC_0RG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RG_0RD0RC_0LE1RB_1LF---_0LA0RC_0LG0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110110 d1=100110 d1a=1 *)
Lemma sbc7_11371_03 : ~halts (TM_from_str "1RB1RD_1LC1LG_0LD0RD_1RE0LB_1RF---_0RA0LG_0LF0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;1;0] [1;0;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_11371_04 : ~halts (TM_from_str "1RB1RD_1LC1LG_0LE1RD_0RF0RB_0RA1LF_0LB0RA_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_11371_05 : ~halts (TM_from_str "1RB1RD_1LC1LG_0LE1RD_0RF0RB_0RA1LF_0LB0RA_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_11371_06 : ~halts (TM_from_str "1RB1RD_1LC1LG_0LE1RD_0RF0RB_0RA1LF_0LB0RC_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_11371_07 : ~halts (TM_from_str "1RB1RD_1LC1LG_0LF0RA_0RE0LD_0RB0LB_1LG---_1RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_11371_08 : ~halts (TM_from_str "1RB1RD_1LC1LG_0RG0LD_0LE0RC_1RF0LA_0RA1RE_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=011101 d1a=01 *)
Lemma sbc7_11371_09 : ~halts (TM_from_str "1RB1RD_1LC1LG_1LD0LB_1LE0LF_0RA0RA_0LB1RE_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RG_1RD0RB_1RE0RF_0LA0LA_0RB1LE_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;1;1;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11371_10 : ~halts (TM_from_str "1RB1RD_1LC1LG_1LD1LB_1RE0LF_1LC0RA_0LB0RD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RG_1RD1RB_1LE0RF_1RC0LA_0RB0LD_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11371_11 : ~halts (TM_from_str "1RB1RD_1LC1LG_1LD1LB_1RE0LF_1LC0RA_0LE0RD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RG_1RD1RB_1LE0RF_1RC0LA_0RE0LD_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_11371_12 : ~halts (TM_from_str "1RB1RD_1LC1LG_1RA0LB_0LE---_1LB0RF_1RG1RF_0RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_11371_13 : ~halts (TM_from_str "1RB1RD_1LC1LG_1RA0LB_0LE---_1LE0RF_1RG1RF_0RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11371_14 : ~halts (TM_from_str "1RB1RD_1LC1LG_1RA0LB_0LE---_1RF0RF_1RG1LG_0RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.
