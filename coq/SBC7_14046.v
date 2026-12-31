(* SBC7_14046.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14046) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14046_00 : ~halts (TM_from_str "1RB0LE_1LC1RC_0LE0RD_0LA0RB_1LF1LG_0RE0LD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LC_0RE0LD_0RA0LB_1RF1RG_0LE0RD_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14046_01 : ~halts (TM_from_str "1RB0LE_1LC1RC_0LE0RD_0LA0RB_1LF1LG_1RC0LD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LC_0RE0LD_0RA0LB_1RF1RG_1LC0RD_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14046_02 : ~halts (TM_from_str "1RB0LE_1LC1RC_0RA0LD_1LA0LG_1LF0RC_0LD0RB_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14046_03 : ~halts (TM_from_str "1RB0LE_1LC1RC_0RA0LD_1LA1LC_1LF0RC_1LG0RB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B A [1] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14046_04 : ~halts (TM_from_str "1RB0LE_1LC1RC_0RA0LD_1LA1LC_1LF0RD_1LG0RB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B A [1] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14046_05 : ~halts (TM_from_str "1RB0LE_1LC1RC_0RA0LD_1LA1RG_1LF0RC_0LG0RB_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B A [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_14046_06 : ~halts (TM_from_str "1RB0LE_1LC1RC_1LF0RD_---1LE_1LC0RF_1RG0LE_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LC_1RF0LD_---1RE_1RC0LF_1LG0RE_0RE1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C F [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14046_07 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LA0RB_1LA0RG_1LF---_1RD0LC_1RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LD_0RA0LB_1RA0LG_1RF---_1LD0RC_1LD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14046_08 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LD0LD_0RE0LA_0LF0RG_1RG0RE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_14046_09 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LD1RB_1RE0LA_0LF1RG_0RD1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_14046_10 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LD1RB_1RE0LA_0LF1RG_1RA1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G D [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_14046_11 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LD1RB_1RE0LA_1LF1RG_0RE1RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=010011 d1=010111 d1a=- *)
Lemma sbc7_14046_12 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LE1RB_0RB---_1RF0RE_1LG0RC_0LA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B D [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14046_13 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LF0LD_1RE0RG_0RB0RE_0LA0RC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14046_14 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LF0LD_1RE0RG_0RB0RE_0LA0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
