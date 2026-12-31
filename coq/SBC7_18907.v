(* SBC7_18907.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18907) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_18907_00 : ~halts (TM_from_str "1RB0RC_1LA1LE_---1RD_0LB0RG_1LF0RD_0LG0LD_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RE_---1LD_0RB0LG_1RF0LD_0RG0RD_1LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [1;0] [0] [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18907_01 : ~halts (TM_from_str "1RB0RC_1LA1LE_0RG1RD_0LB---_0LF0RA_1RC0LC_1LE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18907_02 : ~halts (TM_from_str "1RB0RC_1LA1RC_0RF1LD_0LE0LC_1RC1LD_1RD1RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F A [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=111001 d1=111111 d1a=11 *)
Lemma sbc7_18907_03 : ~halts (TM_from_str "1RB0RC_1LA1RD_---0RD_1RE1RA_1LF1RF_1LA0LG_0LE1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [0] [1] [1;0] [1] [1;1;1;0;0;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18907_04 : ~halts (TM_from_str "1RB0RC_1LA1RD_1LE1LB_1RE0RB_1RF0LF_1RG1LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A B D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18907_05 : ~halts (TM_from_str "1RB0RC_1LA1RE_0LA1RD_1LE0LB_1RA0LF_0LG---_0LD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A C [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18907_06 : ~halts (TM_from_str "1RB0RC_1LA1RE_0LA1RD_1LE0LB_1RA0LF_0LG---_1LD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A C [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18907_07 : ~halts (TM_from_str "1RB0RC_1LA1RE_0LA1RD_1LE1RA_1RA0LF_0LG---_1LD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A C [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18907_08 : ~halts (TM_from_str "1RB0RC_1LA1RE_0LG1RD_1LE1RA_1RA0LF_0LG---_0LD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A C [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_18907_09 : ~halts (TM_from_str "1RB0RC_1LA1RE_0RA1RD_0LE0LC_1RG1LF_0LD0RE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A G [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18907_10 : ~halts (TM_from_str "1RB0RC_1LA1RE_1LG1RD_1LE1RA_1RA0LF_0LG---_1LD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A C [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_18907_11 : ~halts (TM_from_str "1RB0RC_1LA1RE_1RA1RD_1LB---_1RC1LF_0LC0LG_1LB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C E [1] [0] [0;0;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_18907_12 : ~halts (TM_from_str "1RB0RC_1LA1RE_1RA1RD_1LB---_1RC1LF_1LA0LG_1LF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A C [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_18907_13 : ~halts (TM_from_str "1RB0RC_1LA1RE_1RA1RD_1LB0LE_1RC1LF_0LG0LD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C E [1] [0] [0;0;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18907_14 : ~halts (TM_from_str "1RB0RC_1LA1RE_1RD1RD_1LE0LB_1RA0LF_0LG---_0LD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A C [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.
