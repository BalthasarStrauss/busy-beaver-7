(* SBC7_12485.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12485) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_12485_00 : ~halts (TM_from_str "1RB1RG_1RC0RA_0LD1RD_1RA1LE_0LC0LF_1LE0LD_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_12485_01 : ~halts (TM_from_str "1RB1RG_1RC0RA_0LD1RD_1RA1LE_0LC0LF_1LE0RE_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_12485_02 : ~halts (TM_from_str "1RB1RG_1RC0RA_0LD1RD_1RA1LE_0LC0LF_1RC0LD_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_12485_03 : ~halts (TM_from_str "1RB1RG_1RC0RA_0LD1RD_1RA1LE_0LC0LF_1RC0LD_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_12485_04 : ~halts (TM_from_str "1RB1RG_1RC0RA_0LD1RD_1RA1LE_0LC0LF_1RC0RE_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_12485_05 : ~halts (TM_from_str "1RB1RG_1RC0RA_0LD1RD_1RA1LE_0LC0LF_1RC0RE_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_12485_06 : ~halts (TM_from_str "1RB1RG_1RC0RA_0LD1RD_1RA1LE_1LB0LF_1LE0LD_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_12485_07 : ~halts (TM_from_str "1RB1RG_1RC0RA_0LD1RD_1RA1LE_1LB0LF_1LE0LD_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_12485_08 : ~halts (TM_from_str "1RB1RG_1RC0RA_0LD1RD_1RA1LE_1LB0LF_1RC0LD_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_12485_09 : ~halts (TM_from_str "1RB1RG_1RC0RA_0LD1RD_1RA1LE_1LB0LF_1RC0LD_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_12485_10 : ~halts (TM_from_str "1RB1RG_1RC0RA_0LD1RD_1RA1LE_1LF0LF_1RC0LD_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_12485_11 : ~halts (TM_from_str "1RB1RG_1RC0RA_0LD1RD_1RA1LE_1LF0LF_1RC0LD_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_12485_12 : ~halts (TM_from_str "1RB1RG_1RC0RA_0LD1RD_1RA1LE_1RE0LF_1LC0LD_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_12485_13 : ~halts (TM_from_str "1RB1RG_1RC0RA_0LD1RD_1RA1LE_1RE0LF_1LC0LD_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_12485_14 : ~halts (TM_from_str "1RB1RG_1RC0RA_0LD1RD_1RA1LE_1RE0LF_1LE0LD_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.
