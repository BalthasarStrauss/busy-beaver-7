(* SBC7_18890.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18890) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18890_00 : ~halts (TM_from_str "1RB0RC_0LA1RE_1LD0RF_0LE0RC_1RF0LF_0RB0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18890_01 : ~halts (TM_from_str "1RB0RC_0LA1RE_1RD0LA_1LE0LB_1RA0LF_0LG---_0LD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A C [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18890_02 : ~halts (TM_from_str "1RB0RC_0LA1RE_1RD0LA_1LE0LB_1RA0LF_0LG---_1LD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A C [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18890_03 : ~halts (TM_from_str "1RB0RC_0LA1RE_1RD0LA_1LE1RA_1RA0LF_0LG---_1LD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A C [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18890_04 : ~halts (TM_from_str "1RB0RC_0LA1RE_1RD1RD_1LE0LB_1RA0LF_0LG---_0LD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A C [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18890_05 : ~halts (TM_from_str "1RB0RC_0LA1RE_1RD1RD_1LE0LB_1RA0LF_0LG---_1LD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A C [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18890_06 : ~halts (TM_from_str "1RB0RC_0LA1RE_1RD1RD_1LE1RA_1RA0LF_0LG---_0LD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A C [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_18890_07 : ~halts (TM_from_str "1RB0RC_0LA1RG_1LD---_0LE0RA_1LF0RA_1RD0LF_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_18890_08 : ~halts (TM_from_str "1RB0RC_0LA1RG_1RD0LF_0LE0RA_1LC1RE_1LD1RF_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D A [0] [1] [1;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;1;0;1;0] (@nil Sym) [1;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18890_09 : ~halts (TM_from_str "1RB0RC_0LA1RG_1RD0LF_1LE0RF_1LC0LE_1LE1RB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1LG_1LD0RF_1RE0LF_1RC0RE_1RE1LB_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18890_10 : ~halts (TM_from_str "1RB0RC_0LB0LC_0LD1RE_1RE1LF_0RF0LB_1LC1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RB0RC_0RD1LE_1LE1RF_0LF0RB_1RC1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18890_11 : ~halts (TM_from_str "1RB0RC_0LB0LC_0RD0RG_1LE1RF_0LF0RA_1RC0LC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18890_12 : ~halts (TM_from_str "1RB0RC_0LB0RC_0RD0RG_1LE1RF_0LF0RA_1RC0LC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18890_13 : ~halts (TM_from_str "1RB0RC_0LB1LA_0RE0RD_0LE---_1LF1RG_0LG0RA_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_18890_14 : ~halts (TM_from_str "1RB0RC_0LB1LA_1RE0LD_1LC0LF_1RD1RF_1RA1RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E A [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.
