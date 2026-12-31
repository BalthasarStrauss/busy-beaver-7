(* SBC7_9943.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9943) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_9943_00 : ~halts (TM_from_str "1RB1LF_0RC1RG_0RD0RB_1RE1RA_1LA0LA_0LE1RF_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9943_01 : ~halts (TM_from_str "1RB1LF_0RC1RG_0RD0RB_1RE1RE_0LA0LA_1LE1LC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9943_02 : ~halts (TM_from_str "1RB1LF_0RC1RG_0RD0RB_1RE1RF_0LA0LA_1LE1RE_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_9943_03 : ~halts (TM_from_str "1RB1LF_0RC1RG_1LB1LD_1RC1RE_0RD0LA_1RD1LC_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011101 d1=000101 d1a=- *)
Lemma sbc7_9943_04 : ~halts (TM_from_str "1RB1LF_0RC1RG_1LD0LG_1LE---_1LG1RA_1RE0RF_1RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LG_1RD0RG_1RE---_1RG1LA_1LE0LF_1LE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;1;0;1] [0;0;0;1;0;1] [1;1;0;0;0;0] (@nil Sym) [1;1;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_9943_05 : ~halts (TM_from_str "1RB1LF_0RC1RG_1LD0RA_0LE0RC_0RA1LE_0RF0LC_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1100 d1a=- *)
Lemma sbc7_9943_06 : ~halts (TM_from_str "1RB1LF_0RC1RG_1LD0RA_0LE0RC_1LG1LF_0RF0LC_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_9943_07 : ~halts (TM_from_str "1RB1LF_0RC1RG_1LD0RA_0LE1RB_1RA0LF_1LD0RC_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_9943_08 : ~halts (TM_from_str "1RB1LF_0RC1RG_1LD0RA_0LE1RB_1RA0LF_1LD0RF_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_9943_09 : ~halts (TM_from_str "1RB1LF_0RC1RG_1LD0RA_0LE1RF_1RA0LF_1LD0RC_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9943_10 : ~halts (TM_from_str "1RB1LF_0RC1RG_1LD0RB_1RE---_0LA0LA_1LE1RF_0RE1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_9943_11 : ~halts (TM_from_str "1RB1LF_0RC1RG_1LD0RG_0LE0LC_0RA1LE_0RD0RA_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_9943_12 : ~halts (TM_from_str "1RB1LF_0RC1RG_1LD0RG_0LE0LC_0RA1LE_0RD0RD_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9943_13 : ~halts (TM_from_str "1RB1LF_0RC1RG_1LD1RE_0LE---_0RF1RF_0LA0RB_0LG0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9943_14 : ~halts (TM_from_str "1RB1LF_0RC1RG_1LD1RE_0LE0LC_0RF1RF_0LA0RB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
