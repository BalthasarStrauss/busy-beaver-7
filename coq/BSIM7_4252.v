(* BSIM7_4252.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4252) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1179765145978 ops=32974539 p=9 *)
Lemma bsim_4252_00 : halts (TM_from_str "1RB0LD_1LC1RE_0RA0LD_1LA1RG_0RF0RC_0RC1RD_0LA---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 32974555). vm_cast_no_check (eq_refl (Some true)). Qed.
