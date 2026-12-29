(* SBC7_6699.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6699) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_6699_00 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RE0LD_1LC0LF_1RD1RA_0RA1RF_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_6699_01 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RE0LD_1LC0LF_1RD1RA_0RG1RF_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_6699_02 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RE0LD_1LC0LF_1RD1RA_1LE1RF_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6699_03 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RE0LD_1LC1LE_0RF0RF_1RA0LB_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6699_04 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RE0LD_1LC1LE_0RF0RF_1RA0LD_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_6699_05 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RE0LD_1LC1LF_1RD1RA_1RC1RA_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_6699_06 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RF0LD_0LE1LF_1LC1RB_1RA0RC_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_6699_07 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RF0LD_0LE1LF_1LC1RE_1RA0RC_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_6699_08 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RF0LD_1LE0RC_0LC0LB_0RA0LC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LC_1LF0RD_1RE0LC_0RC0RB_0LA0RC_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_6699_09 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RF0LD_1LE0RG_0LC0LB_0RA0LC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LC_1LF0RD_1RE0LG_0RC0RB_0LA0RC_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_6699_10 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RF0LD_1LE1RA_0LC1LB_1RD1LA_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_6699_11 : ~halts (TM_from_str "1RB0RG_1LC0RD_---0LD_0RE1LE_0LF1RA_1LD1LE_1RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_6699_12 : ~halts (TM_from_str "1RB0RG_1LC0RD_---0LD_1LE0LB_0LF0LA_0RG0RE_1RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LD_---0RD_1RE0RB_0RF0RA_0LG0LE_1LA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [1;0;1;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_6699_13 : ~halts (TM_from_str "1RB0RG_1LC0RD_---0LD_1LE0LB_0LF0LA_0RG0RF_1RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LD_---0RD_1RE0RB_0RF0RA_0LG0LF_1LA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [1;0;1;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_6699_14 : ~halts (TM_from_str "1RB0RG_1LC0RD_---0LD_1LE0LB_0LF0LA_0RG0RG_1RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LD_---0RD_1RE0RB_0RF0RA_0LG0LG_1LA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [1;0;1;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.
