(* SBC7_19536.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19536) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19536_00 : ~halts (TM_from_str "1RB1LC_1LC1RE_0LD0LD_0LE0LA_1RF0LA_0RG---_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G F [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19536_01 : ~halts (TM_from_str "1RB1LC_1LC1RE_0LD0LD_0LE0LE_1RF0LA_0RG---_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G F [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19536_02 : ~halts (TM_from_str "1RB1LC_1LC1RE_0LD0LD_0LE0RC_1RF0LA_0RG---_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G F [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_19536_03 : ~halts (TM_from_str "1RB1LC_1LC1RE_0LD0LD_0LE0RF_1RF0LA_0RG---_0RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D E [0] [0] [0;0;1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19536_04 : ~halts (TM_from_str "1RB1LC_1LC1RE_0LD0LD_0LE1LB_1RF0LA_0RG---_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G F [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19536_05 : ~halts (TM_from_str "1RB1LC_1LC1RE_0LD0LD_0LE1RD_1RF0LA_0RG---_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B G [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19536_06 : ~halts (TM_from_str "1RB1LC_1LC1RE_0LD0RA_0LE0LA_1RF0LA_0RG---_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G F [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19536_07 : ~halts (TM_from_str "1RB1LC_1LC1RE_0LD0RA_0LE0LE_1RF0LA_0RG---_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B G [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19536_08 : ~halts (TM_from_str "1RB1LC_1LC1RE_0LD0RA_0LE1LB_1RF0LA_0RG---_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G F [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19536_09 : ~halts (TM_from_str "1RB1LC_1LC1RE_0LD0RA_0LE1RD_1RF0LA_0RG---_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G F [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_19536_10 : ~halts (TM_from_str "1RB1LC_1LC1RE_0LE0LD_0LE1RC_1RF0LA_0RG---_1RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B G [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [1;0;0;1;0;0] [0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19536_11 : ~halts (TM_from_str "1RB1LC_1LC1RE_0LE0RD_0RB0RD_1RF0LF_0RB1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19536_12 : ~halts (TM_from_str "1RB1LC_1LC1RE_0LE1LD_0RB1RF_1RD0LD_0LA0RG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19536_13 : ~halts (TM_from_str "1RB1LC_1LC1RE_0LE1RD_0RF0LA_1RF1LC_0RB0LG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19536_14 : ~halts (TM_from_str "1RB1LC_1LC1RE_0LG0LD_1LA---_0LF0RE_1LE0RA_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1LE_0RG0RD_1RA---_0RF0LE_1RE0LA_1RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.
