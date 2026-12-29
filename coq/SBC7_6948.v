(* SBC7_6948.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6948) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6948_00 : ~halts (TM_from_str "1RB1LA_0LC0RA_0LG1RD_1LE0LC_0RA0LF_1LD0RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0LA_0RG1LD_1RE0RC_0LA0RF_1RD0LA_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6948_01 : ~halts (TM_from_str "1RB1LA_0LC0RA_0LG1RD_1LE0LC_1RB0LF_1LD0RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0LA_0RG1LD_1RE0RC_1LB0RF_1RD0LA_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6948_02 : ~halts (TM_from_str "1RB1LA_0LC0RA_0LG1RD_1LE0LC_1RB0LF_1LD0RE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0LA_0RG1LD_1RE0RC_1LB0RF_1RD0LE_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6948_03 : ~halts (TM_from_str "1RB1LA_0LC0RA_0LG1RD_1LE0LC_1RF0LF_1LD0RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0LA_0RG1LD_1RE0RC_1LF0RF_1RD0LA_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110101 d1=010101 d1a=- *)
Lemma sbc7_6948_04 : ~halts (TM_from_str "1RB1LA_0LC0RC_1RA1RD_0RE0RG_0LF0RB_1LC1LE_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_6948_05 : ~halts (TM_from_str "1RB1LA_0LC0RC_1RE1LD_0RA0LE_1LF0LG_1LC0LF_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0LC_1LE1RD_0LA0RE_1RF0RG_1RC0RF_---1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_6948_06 : ~halts (TM_from_str "1RB1LA_0LC0RD_1LF1RD_1RE0LA_0RF0RB_1RC0RG_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6948_07 : ~halts (TM_from_str "1RB1LA_0LC0RD_1RD0RB_1RE1RG_1LF0LE_0RA1LE_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6948_08 : ~halts (TM_from_str "1RB1LA_0LC0RD_1RE1LD_0LB0RA_0RF---_0RG0RE_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6948_09 : ~halts (TM_from_str "1RB1LA_0LC0RD_1RE1LD_0LB0RA_0RF---_0RG0RE_1RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_6948_10 : ~halts (TM_from_str "1RB1LA_0LC0RD_1RG1RD_1RE0LA_0RF0RB_1RC1LF_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_6948_11 : ~halts (TM_from_str "1RB1LA_0LC0RE_1LD1LC_1RB0LB_0RA1RF_1LC0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0LE_1RD1RC_1LB0RB_0LA1LF_1RC0LG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_6948_12 : ~halts (TM_from_str "1RB1LA_0LC0RF_1LD0RD_1RE0LF_1LE1LF_0LG0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0LF_1RD0LD_1LE0RF_1RE1RF_0RG0LA_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101011 d1=011011 d1a=01 *)
Lemma sbc7_6948_13 : ~halts (TM_from_str "1RB1LA_0LC0RF_1LD1LC_1LE---_0RA0RG_0LG0RE_1LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0LF_1RD1RC_1RE---_0LA0LG_0RG0LE_1RB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_6948_14 : ~halts (TM_from_str "1RB1LA_0LC0RF_1LE0RD_0RB0RA_0RA1LF_0RG---_1RD0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.
