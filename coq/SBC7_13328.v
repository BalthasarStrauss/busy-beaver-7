(* SBC7_13328.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13328) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13328_00 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RE1LD_0RA1RE_0LB0RA_0RE1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_13328_01 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RG0LD_1LE1LE_1LA1LB_1RG0RC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1LG0RD_1RE1RE_1RA1RB_1LG0LC_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F E C [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13328_02 : ~halts (TM_from_str "1RB0LB_1LC0RG_---0LD_1LE0RD_1RF0LD_0LD0RA_0RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13328_03 : ~halts (TM_from_str "1RB0LB_1LC0RG_---0LD_1LE0RD_1RF0LD_0LD0RA_0RF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13328_04 : ~halts (TM_from_str "1RB0LB_1LC0RG_---0LD_1LE0RD_1RF0LD_0LD0RA_0RF1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13328_05 : ~halts (TM_from_str "1RB0LB_1LC0RG_---0LD_1LE0RD_1RF0RG_0LD0RA_0RF1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=110101 d1=101101 d1a=101 *)
Lemma sbc7_13328_06 : ~halts (TM_from_str "1RB0LB_1LC0RG_---0LD_1LE1RF_1RD1RF_1LA0RA_1LF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F G [0] [1] [1;0;1] [1] [1;1;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1011 d1a=1011 *)
Lemma sbc7_13328_07 : ~halts (TM_from_str "1RB0LB_1LC0RG_---0LD_1RD1LE_1LF0LD_1RF1RG_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13328_08 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LA1LD_1RE0RF_0LD1RE_1LA---_1LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13328_09 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LA1LD_1RE1RF_0LD1RE_0RG---_1LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_13328_10 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LD0LD_1RE0LA_1RF---_0RG1RE_1RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G F [0] [0] [1;0;0] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13328_11 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LD1LC_1RE0LB_0RF1RA_---0RG_1RE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_0RD1RC_1LE0RB_0LF1LA_---0LG_1LE1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13328_12 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LD1LC_1RE0LB_0RF1RA_---0RG_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_0RD1RC_1LE0RB_0LF1LA_---0LG_1LE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13328_13 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LD1RC_1RG0LE_0RD0LF_1LA---_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_0RD1LC_1LG0RE_0LD0RF_1RA---_1RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G F B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13328_14 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LD1RD_1RG0LE_0RD0LF_1LA---_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_0RD1LD_1LG0RE_0LD0RF_1RA---_1RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G F B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
