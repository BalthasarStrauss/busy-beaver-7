(* SBC7_16765.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16765) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16765_00 : ~halts (TM_from_str "1RB1RC_1LA1LD_0RF0RB_1RA0LE_0RD1LF_0LG0RA_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A A C [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16765_01 : ~halts (TM_from_str "1RB1RC_1LA1LD_0RG0LB_0LE---_1RF0LF_0RA0LD_1RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16765_02 : ~halts (TM_from_str "1RB1RC_1LA1LD_0RG0RB_---0LE_0RG1LF_0LB0RA_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A A C [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16765_03 : ~halts (TM_from_str "1RB1RC_1LA1LD_0RG0RB_---0LE_0RG1LF_0LB1LC_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A A C [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16765_04 : ~halts (TM_from_str "1RB1RC_1LA1LD_0RG0RB_---0LE_0RG1LF_0LB1LE_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A A C [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16765_05 : ~halts (TM_from_str "1RB1RC_1LA1LD_1RD0LD_0RA1LE_0LC0RF_---0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16765_06 : ~halts (TM_from_str "1RB1RC_1LA1LD_1RD0LD_0RA1LE_0LC0RF_0RA1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16765_07 : ~halts (TM_from_str "1RB1RC_1LA1LD_1RF0LD_0RA1LE_0LC0RF_0RA1LG_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_16765_08 : ~halts (TM_from_str "1RB1RC_1LA1LD_1RF0LD_0RA1LE_0LC1RG_0RA0RE_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16765_09 : ~halts (TM_from_str "1RB1RC_1LA1LE_0LB1RD_0RE0LF_1LC0RC_---0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RE_0RB1LD_0LE0RF_1RC0LC_---0RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16765_10 : ~halts (TM_from_str "1RB1RC_1LA1LE_0LB1RD_0RE0LF_1LC0RC_0LB1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RE_0RB1LD_0LE0RF_1RC0LC_0RB1RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16765_11 : ~halts (TM_from_str "1RB1RC_1LA1LE_0LB1RD_0RE0LF_1LC0RC_0LC0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RE_0RB1LD_0LE0RF_1RC0LC_0RC0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16765_12 : ~halts (TM_from_str "1RB1RC_1LA1LE_0LB1RD_0RE0LF_1LF0RC_0LB1RG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RE_0RB1LD_0LE0RF_1RF0LC_0RB1LG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_16765_13 : ~halts (TM_from_str "1RB1RC_1LA1LE_0LB1RD_0RE1LG_1LF0RC_0LB0LD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RE_0RB1LD_0LE1RG_1RF0LC_0RB0RD_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16765_14 : ~halts (TM_from_str "1RB1RC_1LA1LE_0LB1RD_1LC0RE_0LF0RC_0RD0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RE_0RB1LD_1RC0LE_0RF0LC_0LD0RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
