(* SBC7_14047.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14047) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14047_00 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LF0LD_1RE1RG_0RB0RE_0LA0LA_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14047_01 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LF0LD_1RE1RG_0RB0RE_0LA0RC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_14047_02 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LF0LD_1RE1RG_0RB0RE_0LA0RC_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14047_03 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LF0LD_1RE1RG_0RB0RE_0LA0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_14047_04 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LF0RB_0RE0LA_0RB1RG_1LD1LC_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_14047_05 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LF1RB_1LE0RG_0RB1RE_1RA0LA_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_14047_06 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LF1RB_1LE0RG_0RB1RE_1RA0LA_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_14047_07 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LF1RB_1LE1RG_0RB1RE_1RA0LA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_14047_08 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LF1RB_1LE1RG_0RB1RE_1RA0LA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_14047_09 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LF1RB_1LE1RG_0RB1RE_1RA0LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_14047_10 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LF1RB_1RE0RG_0RB0RG_1RA0LA_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G D [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_14047_11 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LF1RB_1RE0RG_0RB1RE_1RA0LA_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_14047_12 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LF1RB_1RE0RG_0RB1RE_1RA0LA_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_14047_13 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LF1RB_1RE0RG_0RB1RG_1RA0LA_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G D [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_14047_14 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LF1RB_1RE1RG_0RB1RE_1RA0LA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.
