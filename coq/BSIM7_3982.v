(* BSIM7_3982.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3982) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=104038387867 ops=31438399 p=12 *)
Lemma bsim_3982_00 : halts (TM_from_str "1RB1RG_0LC1RA_1LE0LD_1RC1RE_0RD0LF_1LA1RB_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31438415). vm_cast_no_check (eq_refl (Some true)). Qed.
