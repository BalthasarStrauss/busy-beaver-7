(* SBC7_3915.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3915) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_3915_00 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LD0RF_1LE0RB_1RC0LA_0LA0RD_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=011011 d1a=- *)
Lemma sbc7_3915_01 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LD1LA_1LE0LC_1RD1LF_1LC---_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LG_1RD1RA_1RE0RC_1LD1RF_1RC---_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_3915_02 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LD1LA_1RE0LC_1RF0LC_1LD0RA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_3915_03 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LD1LA_1RE0LF_1RF0LC_1LD0RA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_3915_04 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LD1LA_1RE1RC_1RF0LC_1LD0RA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A F C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3915_05 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LD1LE_0LE0LC_1RF1LF_1RD0RA_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_3915_06 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LD1LE_1RC---_1LB1LA_0LB1LD_1LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LG_1RD1RE_1LC---_1RB1RA_0RB1RD_1RF1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=011011 d1a=- *)
Lemma sbc7_3915_07 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LD1LG_1LE0LC_1RD1LF_1LC---_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LG_1RD1RG_1RE0RC_1LD1RF_1RC---_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_3915_08 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LD1RA_0LE---_1LB0LF_0RC1LD_0RC1RG") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_3915_09 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LD1RA_0LE0LF_1RA0LF_1RG1LD_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_3915_10 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LD1RA_0LE0LF_1RG0LF_0RF1LD_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_3915_11 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LD1RA_0LE0RC_1LA0LF_0RD1LD_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0110 d1a=01 *)
Lemma sbc7_3915_12 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LD1RA_0LE0RC_1LA0LF_0RF1LD_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;1;0] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0110 d1a=01 *)
Lemma sbc7_3915_13 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LD1RA_0LE0RC_1LA0LF_1LA1LD_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;1;0] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0110 d1a=01 *)
Lemma sbc7_3915_14 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LD1RA_0LE0RC_1LE0LF_1LA1LD_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;1;0] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.
