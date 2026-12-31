(* SBC7_15143.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15143) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15143_00 : ~halts (TM_from_str "1RB0RG_0RC0RE_0RD0RB_1LE1RA_0LF1RB_0LA0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15143_01 : ~halts (TM_from_str "1RB0RG_0RC0RE_0RD0RB_1LE1RA_0LF1RB_0LA1LD_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15143_02 : ~halts (TM_from_str "1RB0RG_0RC0RE_0RD0RB_1LE1RA_0LF1RB_0LA1LE_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15143_03 : ~halts (TM_from_str "1RB0RG_0RC0RE_0RD0RB_1LE1RA_0LF1RB_0LA1RF_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_15143_04 : ~halts (TM_from_str "1RB0RG_0RC0RE_1LB0LD_1LE---_1RF0LC_0RA0RF_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A F [1] [0] [0;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_15143_05 : ~halts (TM_from_str "1RB0RG_0RC0RE_1LD0LC_0LE0LF_0RG1RB_1RG1LB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G A [1] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15143_06 : ~halts (TM_from_str "1RB0RG_0RC0RE_1LD1RF_0LE0LG_0RF1LC_0LA0LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LE_1RD1LF_0RE0RG_0LF1RC_0RA0RB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15143_07 : ~halts (TM_from_str "1RB0RG_0RC0RE_1RD0LF_1LB---_1RA0LD_1LA---_0RB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15143_08 : ~halts (TM_from_str "1RB0RG_0RC0RE_1RD0LF_1LB---_1RA0LD_1LA0RE_0RF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011001 d1=010001 d1a=- *)
Lemma sbc7_15143_09 : ~halts (TM_from_str "1RB0RG_0RC0RE_1RD0RF_1LE0RA_1LF0RF_1LC0LD_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F A [1] [0] [0;0;1] [0] [0;1;1;0;0;1] [0;1;0;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15143_10 : ~halts (TM_from_str "1RB0RG_0RC0RE_1RD1LF_0RE1LC_0LF1RA_0LC1LD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15143_11 : ~halts (TM_from_str "1RB0RG_0RC0RE_1RD1LG_1LE---_1RA1RF_0RF0LC_0LE1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G G E [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15143_12 : ~halts (TM_from_str "1RB0RG_0RC0RE_1RD1LG_1LE---_1RA1RF_1RG0LC_0LE1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G G E [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15143_13 : ~halts (TM_from_str "1RB0RG_0RC0RF_0LD0LE_1LE---_1LA0LE_1RA1RD_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15143_14 : ~halts (TM_from_str "1RB0RG_0RC0RF_0LD0RA_1LE0RA_1LA0LE_1LE1RC_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LF_0RD0LA_1RE0LA_1RA0RE_1RE1LC_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
