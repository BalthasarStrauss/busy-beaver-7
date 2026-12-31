(* SBC7_18724.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18724) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18724_00 : ~halts (TM_from_str "1RB0LF_1LC1RD_1RD0LB_1LC1RE_1RF---_0RC0RG_1RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_18724_01 : ~halts (TM_from_str "1RB0LF_1LC1RE_---0LD_1LA1LG_1RA1LG_1LC0RE_0LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_18724_02 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LA1LD_0LE0RD_1RF0RG_0RA1RC_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D E [0] [0] [0;1;1] [0] [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_18724_03 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LE0LD_0RB---_1RF0LA_0RA1LG_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [1;1;0] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_18724_04 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LE0LD_1RE1RA_1RF0LA_0RB0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18724_05 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LE0RD_0RB0RD_1RF1RG_0RB1LC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18724_06 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LE0RD_0RF1LC_1RF0LA_0RB0LG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18724_07 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LE0RD_0RG1LC_1RF0LA_0RB0LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_18724_08 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LG0LD_1RA0LA_0RF0LA_0RB0RF_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_18724_09 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LG0LD_1RA0RC_0RF0LA_0RB0RF_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_18724_10 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LG0LD_1RA0RC_0RF0RC_0RB0RF_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_18724_11 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RC0LD_1LA0RF_1RD---_1RG1LC_1RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_18724_12 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RC0LD_1LA0RF_1RD0RG_1RE1LC_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18724_13 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RC0LD_1RE1LG_0RF---_0LA0RG_1LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_0LC0RD_1LE1RG_0LF---_0RA0LG_1RF0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18724_14 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LG0LD_1LA0RA_0LE0RA_0LC1RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_1RG0RD_1RA0LA_0RE0LA_0RC1LB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
