(* SBC7_4528.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4528) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4528_00 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LD0RB_0RF0LE_1LA0RF_1LE---_0LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LB_1RD0LB_0LF0RE_1RA0LF_1RE---_0RD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4528_01 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LD0RB_0RF0LE_1LA1LF_1LE---_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LB_1RD0LB_0LF0RE_1RA1RF_1RE---_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4528_02 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LD0RB_0RF0LE_1LA1LF_1LE---_0LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LB_1RD0LB_0LF0RE_1RA1RF_1RE---_0RD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4528_03 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LD0RB_0RF0LE_1LA1LF_1LE---_0LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LB_1RD0LB_0LF0RE_1RA1RF_1RE---_0RD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4528_04 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LD0RB_1RF0LE_1LA1LF_1LE0RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LB_1RD0LB_1LF0RE_1RA1RF_1RE0LB_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4528_05 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LD0RB_1RF0LE_1LA1LF_1LE0RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LB_1RD0LB_1LF0RE_1RA1RF_1RE0LC_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4528_06 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LD0RB_1RF0LE_1LA1LF_1LE0RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LB_1RD0LB_1LF0RE_1RA1RF_1RE0LE_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4528_07 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LD0RB_1RF0LE_1LA1LF_1LE1LC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LB_1RD0LB_1LF0RE_1RA1RF_1RE1RC_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4528_08 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LD0RB_1RF0LE_1LA1LF_1LE1LE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LB_1RD0LB_1LF0RE_1RA1RF_1RE1RE_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4528_09 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LD0RE_0LF0LC_0RB0LC_1LA1RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4528_10 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LD0RE_0LF0LC_0RB0RB_1LA1RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4528_11 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LD0RE_0LF0LC_0RB1LD_1LA1RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4528_12 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LD0RE_0LF0LC_0RB1LE_1LA1RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4528_13 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LD0RE_0LF0LC_0RB1LG_1LA1RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4528_14 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LD0RE_0RB0LE_1LF0RD_1LA---_1LF1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.
