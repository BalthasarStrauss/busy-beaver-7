(* BSIM7_11578.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11578) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=85798571502 ops=32214442 p=12 *)
Lemma bsim_11578_00 : halts (TM_from_str "1RB1RE_1LC1LD_1LA0LB_---1LE_1LF0RA_1RG1RB_0LA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32214458). vm_cast_no_check (eq_refl (Some true)). Qed.
