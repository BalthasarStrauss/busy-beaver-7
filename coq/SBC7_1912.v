(* SBC7_1912.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1912) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=101 *)
Lemma sbc7_1912_00 : ~halts (TM_from_str "1RB0LC_0RC0RD_1RD0LF_1RE0RD_1LA1RA_0LG1RE_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_1912_01 : ~halts (TM_from_str "1RB0LC_0RC0RD_1RD0LG_1RE---_1LF1RA_0RD0LC_0LF1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111110 d1=111010 d1a=- *)
Lemma sbc7_1912_02 : ~halts (TM_from_str "1RB0LC_0RC0RD_1RD1LE_0LC0RG_1LF1LC_1LA1LB_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LD_1LD1RE_0RC0LG_1RF1RC_1RA1RB_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_1912_03 : ~halts (TM_from_str "1RB0LC_0RC0RD_1RD1LF_1RE---_1LA0RA_0RG0LE_0LF0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_1912_04 : ~halts (TM_from_str "1RB0LC_0RC0RD_1RD1LF_1RE---_1LA0RA_1RF0LG_1LA0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_1912_05 : ~halts (TM_from_str "1RB0LC_0RC0RD_1RD1LF_1RE---_1LA0RA_1RF0LG_1LA0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_1912_06 : ~halts (TM_from_str "1RB0LC_0RC0RD_1RD1LF_1RE---_1LA0RA_1RG0LE_1LA0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_1912_07 : ~halts (TM_from_str "1RB0LC_0RC0RD_1RD1LF_1RE---_1LA0RA_1RG0LG_1LA0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_1912_08 : ~halts (TM_from_str "1RB0LC_0RC0RD_1RD1LF_1RE0LF_1LA0RA_1RG0LE_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_1912_09 : ~halts (TM_from_str "1RB0LC_0RC0RD_1RD1LF_1RE0LG_1LA0RA_0RD0LE_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_1912_10 : ~halts (TM_from_str "1RB0LC_0RC0RD_1RD1LF_1RE0LG_1LA0RA_1RD0LE_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_1912_11 : ~halts (TM_from_str "1RB0LC_0RC0RD_1RD1LF_1RE0LG_1LF1RA_0RD0LC_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1912_12 : ~halts (TM_from_str "1RB0LC_0RC0RE_0LD---_0LE0RA_1RG1LF_1LD1LE_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LE_0RD---_0RE0LA_1LG1RF_1RD1RE_0LF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1912_13 : ~halts (TM_from_str "1RB0LC_0RC0RE_0LD---_0LE0RA_1RG1LF_1LD1RG_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LE_0RD---_0RE0LA_1LG1RF_1RD1LG_0LF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_1912_14 : ~halts (TM_from_str "1RB0LC_0RC0RE_0LD---_1LE0RD_1RG1LF_0RA0RG_0LD0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.
