(* SBC7_2900.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2900) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2900_00 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RB_1LF0RE_1RC0LD_1LE0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0LB_1RF0LE_1LC0RD_1RE0RG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2900_01 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RB_1LG1LC_0LA1LF_1LB---_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0LB_1RG1RC_0RA1RF_1RB---_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2900_02 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RB_1LG1LC_0LA1LF_1LB0LE_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0LB_1RG1RC_0RA1RF_1RB0RE_---1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2900_03 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RB_1LG1LC_0LA1LF_1RE1LB_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0LB_1RG1RC_0RA1RF_1LE1RB_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_2900_04 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RC_1LA0LC_1RF1RE_0RA0RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_2900_05 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RC_1LA0LC_1RF1RE_0RA1RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_2900_06 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RC_1LA0LC_1RF1RE_0RA1RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_2900_07 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RD_1LA0LC_1RF1RE_0RA0RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_2900_08 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RD_1LA0LC_1RF1RE_0RA1RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_2900_09 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RD_1RB1LE_0LF0LG_0RB0RC_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_2900_10 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RD_1RB1RE_0LF---_0RB1LG_0RG0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2900_11 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RE_1LA0LC_1RF0LC_1RC0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2900_12 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RE_1LA0LC_1RF0LD_1RC0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2900_13 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RE_1LA0LD_1RF---_1RA0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2900_14 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RE_1LA0LD_1RF0LC_1RC0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
