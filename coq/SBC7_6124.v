(* SBC7_6124.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6124) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_6124_00 : ~halts (TM_from_str "1RB0RF_0LC0RD_0LG0RD_1RE0LC_1RF0RA_1LC---_1LD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LD_0RG0LD_1LE0RC_1LF0LA_1RC---_1RD1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6124_01 : ~halts (TM_from_str "1RB0RF_0LC0RD_0RD1LB_1LE1RC_1LA1RF_---0LG_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LD_0LD1RB_1RE1LC_1RA1LF_---0RG_1RD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_6124_02 : ~halts (TM_from_str "1RB0RF_0LC0RD_0RE1RD_0RE0LC_1LF1RA_0LG---_1RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_6124_03 : ~halts (TM_from_str "1RB0RF_0LC0RD_0RF1LD_1RE1RA_0LG1LB_1LE---_1RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_6124_04 : ~halts (TM_from_str "1RB0RF_0LC0RD_1LA0LC_0RE0RC_1LB1RF_0RG0LE_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B D E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_6124_05 : ~halts (TM_from_str "1RB0RF_0LC0RD_1LA0RC_0RE0LE_1LB0RC_1LE0LG_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LD_1RA0LC_0LE0RE_1RB0LC_1RE0RG_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_6124_06 : ~halts (TM_from_str "1RB0RF_0LC0RD_1LA0RC_0RE0LE_1LB0RC_1LG0LF_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LD_1RA0LC_0LE0RE_1RB0LC_1RG0RF_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6124_07 : ~halts (TM_from_str "1RB0RF_0LC0RD_1LA0RC_1RE0LC_1RF0RG_1RG1LB_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6124_08 : ~halts (TM_from_str "1RB0RF_0LC0RD_1LA0RC_1RE0LG_1RF0RG_1RG1LB_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_6124_09 : ~halts (TM_from_str "1RB0RF_0LC0RD_1LA1LC_1RG0RE_0LB---_1RB1LE_0RF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LD_1RA1RC_1LG0LE_0RB---_1LB1RE_0LF0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_6124_10 : ~halts (TM_from_str "1RB0RF_0LC0RD_1LA1LD_0RE0LE_1LB0RC_1LE0LG_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LD_1RA1RD_0LE0RE_1RB0LC_1RE0RG_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_6124_11 : ~halts (TM_from_str "1RB0RF_0LC0RD_1LA1LD_0RE0LE_1LB0RC_1LG0LF_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LD_1RA1RD_0LE0RE_1RB0LC_1RG0RF_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_6124_12 : ~halts (TM_from_str "1RB0RF_0LC0RD_1LD0RC_0LE1RA_1LA1LB_0LA0RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_6124_13 : ~halts (TM_from_str "1RB0RF_0LC0RD_1LD1LB_0RE0LA_1RC1RF_1RG---_0RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_6124_14 : ~halts (TM_from_str "1RB0RF_0LC0RD_1LD1LB_0RE0LA_1RC1RF_1RG---_0RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.
