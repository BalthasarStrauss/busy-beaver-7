(* SBC7_16977.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16977) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16977_00 : ~halts (TM_from_str "1RB1RE_0RC0LC_1LD1RG_0LA0RB_1LF---_0LA0RB_0RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16977_01 : ~halts (TM_from_str "1RB1RE_0RC0LC_1LD1RG_0LA0RB_1LF---_0RB0RB_0RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16977_02 : ~halts (TM_from_str "1RB1RE_0RC0LC_1LD1RG_0LA0RB_1LF---_1RE0RB_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16977_03 : ~halts (TM_from_str "1RB1RE_0RC0LC_1LD1RG_0LA0RB_1LF1LE_---0RB_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16977_04 : ~halts (TM_from_str "1RB1RE_0RC0LC_1LD1RG_0LA0RE_1LF0LE_1RA0RB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16977_05 : ~halts (TM_from_str "1RB1RE_0RC0LC_1LD1RG_0LE0RB_1RB1RF_1LD---_0RD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16977_06 : ~halts (TM_from_str "1RB1RE_0RC0LC_1RD1LG_0RE1LB_0LF1RB_1LD0LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RC_1LD1RG_0LE1RB_0RF1LB_1RD0RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D B [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16977_07 : ~halts (TM_from_str "1RB1RE_0RC0LD_0LD---_0LE0LF_1RF1LD_0RA1LG_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16977_08 : ~halts (TM_from_str "1RB1RE_0RC0LD_0LD---_0LE0LG_1RF1LD_0RA0RG_0RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16977_09 : ~halts (TM_from_str "1RB1RE_0RC0LD_0LD---_0LE0LG_1RF1LD_0RA0RG_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_16977_10 : ~halts (TM_from_str "1RB1RE_0RC0LD_0LD---_1LE1LF_0RG1RF_1RG0LD_1RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G A [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16977_11 : ~halts (TM_from_str "1RB1RE_0RC0LD_0LD1RA_0RE0RG_1LD1LF_0LA---_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16977_12 : ~halts (TM_from_str "1RB1RE_0RC0LD_0RD0RB_1LE1RA_0LF1RG_0LA1LE_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16977_13 : ~halts (TM_from_str "1RB1RE_0RC0LD_0RD0RB_1LE1RA_0LF1RG_0LA1RD_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_16977_14 : ~halts (TM_from_str "1RB1RE_0RC0LD_0RD1RG_1LE1RA_0LF0RB_0LA1RD_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.
