(* SBC7_14629.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14629) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_14629_00 : ~halts (TM_from_str "1RB0RC_0RC0RA_1RD0LD_1LE1RB_1RC0LF_1RF1RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D D B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101100 d1=111100 d1a=11 *)
Lemma sbc7_14629_01 : ~halts (TM_from_str "1RB0RC_0RC0RB_1LD0RF_0LE---_0RG0LF_1RA1LE_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C B [0] [0] [1;0;0] [0] [1;0;1;1;0;0] [1;1;1;1;0;0] [1;0;0;1;0;0] [1;1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=110001 d1=110010 d1a=- *)
Lemma sbc7_14629_02 : ~halts (TM_from_str "1RB0RC_0RC0RB_1RD1RB_0LE1RG_1LF1RE_1LA0LD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F C [0] [0] [0;1;0] [0] [1;1;0;0;0;1] [1;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100100 d1=100101 d1a=101 *)
Lemma sbc7_14629_03 : ~halts (TM_from_str "1RB0RC_0RC0RC_1LB1RD_1LE0RA_0RB1LF_0LG---_1LA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A D [0] [0] [1] [0] [1;0;0;1;0;0] [1;0;0;1;0;1] [1;1;1;1;1;1] [1;0;1] [1;0;0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100100 d1=100101 d1a=101 *)
Lemma sbc7_14629_04 : ~halts (TM_from_str "1RB0RC_0RC0RC_1LB1RD_1LE0RA_1LC1LF_0LG---_0LA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A D [0] [0] [1] [0] [1;0;0;1;0;0] [1;0;0;1;0;1] [1;1;1;1;1;1] [1;0;1] [1;0;0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_14629_05 : ~halts (TM_from_str "1RB0RC_0RC0RC_1LD1RG_0LE---_0LA1LF_1LB0LD_0RE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0LC_1RD1LG_0RE---_0RA1RF_1RB0RD_0LE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E D [1] [0] [0;0;1] [0] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100100 d1=100101 d1a=101 *)
Lemma sbc7_14629_06 : ~halts (TM_from_str "1RB0RC_0RC0RC_1RD0LB_1LE0RA_0RA1LF_0LG---_0LA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A D [0] [0] [1] [0] [1;0;0;1;0;0] [1;0;0;1;0;1] [1;1;1;1;1;1] [1;0;1] [1;0;0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100100 d1=100101 d1a=101 *)
Lemma sbc7_14629_07 : ~halts (TM_from_str "1RB0RC_0RC0RC_1RD0LB_1LE0RA_0RA1LF_0LG---_1LA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A D [0] [0] [1] [0] [1;0;0;1;0;0] [1;0;0;1;0;1] [1;1;1;1;1;1] [1;0;1] [1;0;0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100100 d1=100101 d1a=101 *)
Lemma sbc7_14629_08 : ~halts (TM_from_str "1RB0RC_0RC0RC_1RD0LB_1LE0RA_0RB1LF_0LG---_0LA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A D [0] [0] [1] [0] [1;0;0;1;0;0] [1;0;0;1;0;1] [1;1;1;1;1;1] [1;0;1] [1;0;0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100100 d1=100101 d1a=101 *)
Lemma sbc7_14629_09 : ~halts (TM_from_str "1RB0RC_0RC0RC_1RD1RD_1LE0RA_0RA1LF_0LG---_1LA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A D [0] [0] [1] [0] [1;0;0;1;0;0] [1;0;0;1;0;1] [1;1;1;1;1;1] [1;0;1] [1;0;0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100100 d1=100101 d1a=101 *)
Lemma sbc7_14629_10 : ~halts (TM_from_str "1RB0RC_0RC0RC_1RD1RD_1LE0RA_0RB1LF_0LG---_1LA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A D [0] [0] [1] [0] [1;0;0;1;0;0] [1;0;0;1;0;1] [1;1;1;1;1;1] [1;0;1] [1;0;0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100100 d1=100101 d1a=101 *)
Lemma sbc7_14629_11 : ~halts (TM_from_str "1RB0RC_0RC0RC_1RD1RD_1LE0RA_1LC1LF_0LG---_0LA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A D [0] [0] [1] [0] [1;0;0;1;0;0] [1;0;0;1;0;1] [1;1;1;1;1;1] [1;0;1] [1;0;0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100100 d1=100101 d1a=101 *)
Lemma sbc7_14629_12 : ~halts (TM_from_str "1RB0RC_0RC0RC_1RD1RD_1LE0RA_1LC1LF_0LG---_1LA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A D [0] [0] [1] [0] [1;0;0;1;0;0] [1;0;0;1;0;1] [1;1;1;1;1;1] [1;0;1] [1;0;0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14629_13 : ~halts (TM_from_str "1RB0RC_0RC0RD_0LD0LF_1LE0RE_1LA1RC_1LD0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0LD_0RD0RF_1RE0LE_1RA1LC_1RD0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14629_14 : ~halts (TM_from_str "1RB0RC_0RC0RD_0LD1LC_1LE1RF_1LA0LE_0LF0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0LD_0RD1RC_1RE1LF_1RA0RE_0RF0LG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
