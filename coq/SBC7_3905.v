(* SBC7_3905.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3905) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3905_00 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA0RD_1RE0LC_1RC0RG_1LA0LF_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3905_01 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA0RD_1RE0LF_1RC0RG_1LA0LC_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3905_02 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA0RD_1RE0LF_1RC0RG_1LA0LF_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3905_03 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA0RG_1LE1RF_0LF1RA_0RC1LE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3905_04 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA1RB_1RE0LC_1RC0RG_1LA0LC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3905_05 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA1RB_1RE0LF_1RC0RG_1LA0LC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_3905_06 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA1RD_1RE0LG_1RC0RB_---0LG_1LD1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101001 d1=101101 d1a=1 *)
Lemma sbc7_3905_07 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LD---_1LE0RG_1LA0LE_1RA1LD_0LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LD_1RD---_1RE0LG_1RA0RE_1LA1RD_0RF1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D D E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_3905_08 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LD0RA_0LE0LC_0RF0LC_1RG---_1RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_3905_09 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LD0RF_0RE---_1RF0LF_0LG0RA_1LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_3905_10 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LD1LA_0RE---_1RF0LF_0LG0RA_1LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3905_11 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LD1RB_0LE0RG_1LA1LC_0RB---_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LD_1RD1LB_0RE0LG_1RA1RC_0LB---_0RD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3905_12 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LD1RB_0LE1RF_1LA1LC_0RB0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LD_1RD1LB_0RE1LF_1RA1RC_0LB0RG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3905_13 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LD1RB_0LE1RG_1LA1LC_0RB---_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LD_1RD1LB_0RE1LG_1RA1RC_0LB---_0RG0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_3905_14 : ~halts (TM_from_str "1RB0LF_0RC0RD_1RD---_0LE1RE_0LF1LF_1LG0RA_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LD_1LD---_0RE1LE_0RF1RF_1RG0LA_1RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.
