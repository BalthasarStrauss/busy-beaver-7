(* BSIM7_4127.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4127) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=99432081036 ops=34921365 p=10 *)
Lemma bsim_4127_00 : halts (TM_from_str "1RB1RD_1LC1RA_1RF0LD_0RA0LE_---1LF_0LG1LA_0LC0RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 34921381). vm_cast_no_check (eq_refl (Some true)). Qed.
