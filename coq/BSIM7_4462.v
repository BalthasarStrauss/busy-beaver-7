(* BSIM7_4462.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4462) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=82907602929 ops=29507958 p=12 *)
Lemma bsim_4462_00 : halts (TM_from_str "1RB1LD_1RC1RD_0LD0RB_0LG0RE_1LE1LF_0LA0LD_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29507974). vm_cast_no_check (eq_refl (Some true)). Qed.
